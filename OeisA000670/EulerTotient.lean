/-
  OeisA000670.EulerTotient

  Pure Lean 4 core (no Mathlib):
  * Euler's totient `totient k` (OEIS A000010),
  * Euler's theorem `r ^ φ(k) ≡ 1 (mod k)` for `gcd(r, k) = 1`,
  * the *generalized* Euler congruence valid for EVERY base `r`:
        r ^ (n + φ(k)) ≡ r ^ n   (mod k)     whenever  n ≥ k.

  The non-coprime case is handled without prime factorizations, by the
  "coprime part" splitting `k = k₁ * k₂` with `k₁ ∣ r ^ k`, `gcd(r, k₂) = 1`,
  together with a Chinese-remainder lift obtained by a pigeonhole argument.
-/

namespace OeisA000670

/-! ## Basic modular arithmetic helpers -/

theorem mod_eq_iff_dvd_sub {a b k : Nat} (h : b ≤ a) : a % k = b % k ↔ k ∣ a - b := by
  constructor
  · intro hab
    exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hab)
  · intro ⟨c, hc⟩
    have : a = b + k * c := by omega
    rw [this, Nat.add_mul_mod_self_left]

/-- Two congruences modulo coprime moduli combine into one modulo the product. -/
theorem mod_mul_of_coprime {a b k₁ k₂ : Nat} (hc : Nat.Coprime k₁ k₂)
    (h₁ : a % k₁ = b % k₁) (h₂ : a % k₂ = b % k₂) : a % (k₁ * k₂) = b % (k₁ * k₂) := by
  rcases Nat.le_total b a with hle | hle
  · rw [mod_eq_iff_dvd_sub hle] at h₁ h₂ ⊢
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hc h₁ h₂
  · rw [eq_comm, mod_eq_iff_dvd_sub hle] at h₁ h₂ ⊢
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hc h₁ h₂

theorem gcd_mod_left (a m : Nat) : Nat.gcd (a % m) m = Nat.gcd a m := by
  rw [← Nat.gcd_rec, Nat.gcd_comm]

/-- Cancellation of a coprime additive-multiplicative step on residues `< k`. -/
theorem inj_aux {a c k x y : Nat} (hc : Nat.Coprime k c) (hy : y < k) (hxy : x ≤ y)
    (h : (a + c * x) % k = (a + c * y) % k) : x = y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
  have hle : a + c * x ≤ a + c * (x + d) := by rw [Nat.mul_add]; omega
  rw [eq_comm, mod_eq_iff_dvd_sub hle] at h
  have he : a + c * (x + d) - (a + c * x) = c * d := by rw [Nat.mul_add]; omega
  rw [he] at h
  have hd : k ∣ d := Nat.Coprime.dvd_of_dvd_mul_left hc h
  have : d = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
  omega

theorem inj_aux' {a c k x y : Nat} (hc : Nat.Coprime k c) (hx : x < k) (hy : y < k)
    (h : (a + c * x) % k = (a + c * y) % k) : x = y := by
  rcases Nat.le_total x y with hle | hle
  · exact inj_aux hc hy hle h
  · exact (inj_aux hc hx hle h.symm).symm

/-! ## Injective self-maps of a finite list are surjective (pigeonhole) -/

theorem nodup_map_of_inj {L : List Nat} (hL : L.Nodup) (f : Nat → Nat)
    (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hL.2 (fun x hx y hy h => hinj x (by simp [hx]) y (by simp [hy]) h)⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨b, hb, hfb⟩ := hmem
    have : b = a := hinj b (by simp [hb]) a (by simp) hfb
    exact hL.1 (this ▸ hb)

theorem mem_map_of_inj {L : List Nat} (hL : L.Nodup) (f : Nat → Nat)
    (hmaps : ∀ x ∈ L, f x ∈ L) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) :
    ∀ y ∈ L, y ∈ L.map f := by
  intro y hy
  by_cases hm : y ∈ L.map f
  · exact hm
  · exfalso
    have hnd : (y :: L.map f).Nodup := by
      rw [List.nodup_cons]; exact ⟨hm, nodup_map_of_inj hL f hinj⟩
    have hsub : (y :: L.map f) ⊆ L := by
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hy
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
        exact hmaps b hb
    have := List.Nodup.length_le_of_subset hnd hsub
    simp at this
    omega

theorem perm_map_of_inj {L : List Nat} (hL : L.Nodup) (f : Nat → Nat)
    (hmaps : ∀ x ∈ L, f x ∈ L) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) :
    (L.map f).Perm L := by
  rw [List.perm_ext_iff_of_nodup (nodup_map_of_inj hL f hinj) hL]
  intro y
  constructor
  · intro hy
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    exact hmaps b hb
  · exact mem_map_of_inj hL f hmaps hinj y

theorem prod_perm {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : l₁.prod = l₂.prod := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.prod_cons, ih]
  | swap x y l =>
    simp only [List.prod_cons]
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm x y]
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

/-! ## Euler's totient (OEIS A000010) -/

/-- Reduced residues modulo `k` taken in `[0, k)`. -/
def reducedResidues (k : Nat) : List Nat :=
  (List.range k).filter (fun x => Nat.gcd x k == 1)

/-- Euler's totient function, literally as in OEIS A000010:
  the number of `1 ≤ x ≤ k` with `gcd(x, k) = 1`. -/
def totient (k : Nat) : Nat :=
  (((List.range k).map (· + 1)).filter (fun x => Nat.gcd x k == 1)).length

/-- First terms agree with OEIS A000010: 1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4, ... -/
theorem totient_first_terms :
    (List.range 16).map (fun i => totient (i + 1)) =
      [1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4, 12, 6, 8, 8] := by decide

/-- Counting over `[0, k)` instead of `[1, k]` gives the same number,
  because `gcd 0 k = k = gcd k k`. -/
theorem totient_eq_length_reducedResidues (k : Nat) :
    totient k = (reducedResidues k).length := by
  unfold totient reducedResidues
  have h := congrArg (fun l => (l.filter (fun x => Nat.gcd x k == 1)).length)
    ((@List.range_succ_eq_map k).symm.trans (@List.range_succ k))
  simp only [List.filter_cons, List.filter_append, List.length_append] at h
  have hmap : List.map Nat.succ (List.range k) = (List.range k).map (· + 1) := rfl
  rw [hmap] at h
  have hg : Nat.gcd 0 k = Nat.gcd k k := by simp
  rw [hg] at h
  by_cases hc : k = 1
  · subst hc; decide
  · simp [hc] at h; omega

theorem mem_reducedResidues {k x : Nat} :
    x ∈ reducedResidues k ↔ x < k ∧ Nat.gcd x k = 1 := by
  simp [reducedResidues, List.mem_filter, List.mem_range]

theorem nodup_reducedResidues (k : Nat) : (reducedResidues k).Nodup :=
  List.Nodup.sublist List.filter_sublist List.nodup_range

theorem totient_pos {k : Nat} (hk : 1 ≤ k) : 0 < totient k := by
  by_cases hk1 : k = 1
  · subst hk1; decide
  · rw [totient_eq_length_reducedResidues]
    have hmem : 1 ∈ reducedResidues k := by
      rw [mem_reducedResidues]
      exact ⟨by omega, Nat.gcd_one_left k⟩
    exact List.length_pos_of_mem hmem

theorem coprime_prod {L : List Nat} {k : Nat} (h : ∀ x ∈ L, Nat.Coprime x k) :
    Nat.Coprime L.prod k := by
  induction L with
  | nil => exact Nat.coprime_one_left k
  | cons a L ih =>
    rw [List.prod_cons]
    exact Nat.Coprime.mul_left (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem prod_map_mul_mod (r k : Nat) :
    ∀ L : List Nat, (L.map (fun x => r * x % k)).prod % k = (r ^ L.length * L.prod) % k
  | [] => by simp
  | a :: L => by
    have ih := prod_map_mul_mod r k L
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    calc (r * a % k * (L.map (fun x => r * x % k)).prod) % k
        = ((r * a % k) % k * ((L.map (fun x => r * x % k)).prod % k)) % k := Nat.mul_mod _ _ _
      _ = ((r * a) % k * ((r ^ L.length * L.prod) % k)) % k := by rw [ih, Nat.mod_mod]
      _ = ((r * a) * (r ^ L.length * L.prod)) % k := (Nat.mul_mod _ _ _).symm
      _ = (r ^ (L.length + 1) * (a * L.prod)) % k := by
          congr 1; rw [Nat.pow_succ]; grind

/-! ## Euler's theorem -/

theorem euler_theorem {k r : Nat} (hk : 1 ≤ k) (hr : Nat.Coprime r k) :
    r ^ totient k % k = 1 % k := by
  by_cases hk1 : k = 1
  · subst hk1; simp [Nat.mod_one]
  rw [totient_eq_length_reducedResidues]
  let R := reducedResidues k
  let f : Nat → Nat := fun x => r * x % k
  have hmaps : ∀ x ∈ R, f x ∈ R := by
    intro x hx
    rw [mem_reducedResidues] at hx ⊢
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    show Nat.gcd (r * x % k) k = 1
    rw [gcd_mod_left]
    exact Nat.Coprime.mul_left hr hx.2
  have hinj : ∀ x ∈ R, ∀ y ∈ R, f x = f y → x = y := by
    intro x hx y hy hxy
    rw [mem_reducedResidues] at hx hy
    have h' : (0 + r * x) % k = (0 + r * y) % k := by simpa using hxy
    exact inj_aux' hr.symm hx.1 hy.1 h'
  have hperm := perm_map_of_inj (nodup_reducedResidues k) f hmaps hinj
  have hprod : (R.map f).prod = R.prod := prod_perm hperm
  have key := prod_map_mul_mod r k R
  rw [hprod] at key
  -- key : R.prod % k = (r ^ R.length * R.prod) % k
  have hcop : Nat.Coprime R.prod k :=
    coprime_prod (fun x hx => (mem_reducedResidues.1 hx).2)
  have hrpos : 1 ≤ r ^ R.length := by
    by_cases hr0 : r = 0
    · subst hr0
      exfalso
      exact hk1 (by simpa [Nat.Coprime] using hr)
    · exact Nat.pow_pos (by omega)
  have hle : R.prod ≤ r ^ R.length * R.prod := by
    calc R.prod = 1 * R.prod := (Nat.one_mul _).symm
      _ ≤ r ^ R.length * R.prod := Nat.mul_le_mul_right _ hrpos
  have hdvd : k ∣ (r ^ R.length - 1) * R.prod := by
    rw [Nat.sub_mul, Nat.one_mul]
    exact (mod_eq_iff_dvd_sub hle).1 key.symm
  have hdvd' : k ∣ r ^ R.length - 1 :=
    Nat.Coprime.dvd_of_dvd_mul_right hcop.symm hdvd
  exact (mod_eq_iff_dvd_sub hrpos).2 hdvd'

/-! ## Coprime-part splitting `k = k₁ * k₂` (no primes needed) -/

/-- Repeatedly divide `m` by `gcd(r, m)` (with fuel `f`). -/
def coprimePart (r : Nat) : Nat → Nat → Nat
  | 0, m => m
  | f + 1, m => if Nat.gcd r m = 1 then m else coprimePart r f (m / Nat.gcd r m)

theorem coprimePart_spec (r : Nat) :
    ∀ f m : Nat, ∃ a, m = a * coprimePart r f m ∧ a ∣ r ^ f
  | 0, m => ⟨1, by simp [coprimePart], Nat.one_dvd _⟩
  | f + 1, m => by
    by_cases h : Nat.gcd r m = 1
    · have hcp : coprimePart r (f + 1) m = m := by simp [coprimePart, h]
      exact ⟨1, by rw [hcp, Nat.one_mul], Nat.one_dvd _⟩
    · obtain ⟨a, ha, hdiv⟩ := coprimePart_spec r f (m / Nat.gcd r m)
      refine ⟨Nat.gcd r m * a, ?_, ?_⟩
      · have hcp : coprimePart r (f + 1) m = coprimePart r f (m / Nat.gcd r m) := by
          simp [coprimePart, h]
        rw [hcp, Nat.mul_assoc, ← ha]
        exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right r m)).symm
      · rw [Nat.pow_succ, Nat.mul_comm (r ^ f)]
        exact Nat.mul_dvd_mul (Nat.gcd_dvd_left r m) hdiv

theorem coprimePart_coprime (r : Nat) :
    ∀ f m : Nat, 1 ≤ m → m ≤ f → Nat.Coprime r (coprimePart r f m)
  | 0, m, h1, h2 => by omega
  | f + 1, m, h1, h2 => by
    by_cases h : Nat.gcd r m = 1
    · have hcp : coprimePart r (f + 1) m = m := by simp [coprimePart, h]
      rw [hcp]; exact h
    · have hcp : coprimePart r (f + 1) m = coprimePart r f (m / Nat.gcd r m) := by
        simp [coprimePart, h]
      rw [hcp]
      have hgpos : 0 < Nat.gcd r m := Nat.gcd_pos_of_pos_right _ (by omega)
      have hgle : Nat.gcd r m ≤ m := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right r m)
      have hlt : m / Nat.gcd r m < m := Nat.div_lt_self (by omega) (by omega)
      have hpos : 0 < m / Nat.gcd r m := Nat.div_pos hgle hgpos
      exact coprimePart_coprime r f (m / Nat.gcd r m) (by omega) (by omega)

/-- Chinese-remainder lift by pigeonhole: some `r + k₂ * t` is `≡ 1 (mod k₁)`. -/
theorem crt_lift {k₁ k₂ : Nat} (r : Nat) (hk₁ : 1 ≤ k₁) (hc : Nat.Coprime k₁ k₂) :
    ∃ t, (r + k₂ * t) % k₁ = 1 % k₁ := by
  let L := List.range k₁
  let f : Nat → Nat := fun t => (r + k₂ * t) % k₁
  have hmaps : ∀ x ∈ L, f x ∈ L := fun x _ => List.mem_range.2 (Nat.mod_lt _ (by omega))
  have hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y := fun x hx y hy h =>
    inj_aux' hc (List.mem_range.1 hx) (List.mem_range.1 hy) h
  have hmem := mem_map_of_inj List.nodup_range f hmaps hinj (1 % k₁)
    (List.mem_range.2 (Nat.mod_lt _ (by omega)))
  obtain ⟨t, _, ht⟩ := List.mem_map.1 hmem
  exact ⟨t, ht⟩

/-! ## Generalized Euler congruence for every base -/

/-- **Generalized Euler congruence.** For every modulus `k ≥ 1`, every base `r`
  (coprime to `k` or not) and every exponent `n ≥ k`,
  `r ^ (n + φ(k)) ≡ r ^ n (mod k)`. -/
theorem pow_add_totient_mod {k : Nat} (r : Nat) {n : Nat} (hk : 1 ≤ k) (hn : k ≤ n) :
    r ^ (n + totient k) % k = r ^ n % k := by
  obtain ⟨k₁, hsplit, hdiv⟩ := coprimePart_spec r k k
  have h2 : Nat.Coprime r (coprimePart r k k) := coprimePart_coprime r k k hk (Nat.le_refl k)
  generalize coprimePart r k k = k₂ at hsplit h2
  have h12 : Nat.Coprime k₁ k₂ :=
    Nat.Coprime.coprime_dvd_left hdiv (Nat.Coprime.pow_left k h2)
  have hk1pos : 1 ≤ k₁ := by
    rcases Nat.eq_zero_or_pos k₁ with h0 | h0
    · subst h0; simp at hsplit; omega
    · exact h0
  have hk2pos : 1 ≤ k₂ := by
    rcases Nat.eq_zero_or_pos k₂ with h0 | h0
    · subst h0; simp at hsplit; omega
    · exact h0
  -- modulo k₁ both sides vanish
  have hmod1 : r ^ (n + totient k) % k₁ = r ^ n % k₁ := by
    have d1 : k₁ ∣ r ^ n := Nat.dvd_trans hdiv (Nat.pow_dvd_pow r hn)
    have d2 : k₁ ∣ r ^ (n + totient k) := Nat.dvd_trans hdiv (Nat.pow_dvd_pow r (by omega))
    rw [Nat.mod_eq_zero_of_dvd d1, Nat.mod_eq_zero_of_dvd d2]
  -- modulo k₂ use Euler's theorem on a unit lift of r
  obtain ⟨t, ht⟩ := crt_lift r hk1pos h12
  have hu1 : Nat.Coprime (r + k₂ * t) k₁ := by
    show Nat.gcd _ _ = 1
    rw [← gcd_mod_left, ht, gcd_mod_left]; exact Nat.gcd_one_left k₁
  have hu2 : Nat.Coprime (r + k₂ * t) k₂ := by
    show Nat.gcd _ _ = 1
    rw [← gcd_mod_left, Nat.add_mul_mod_self_left, gcd_mod_left]; exact h2
  have hu : Nat.Coprime (r + k₂ * t) k := by
    rw [hsplit]; exact Nat.Coprime.mul_right hu1 hu2
  have he := euler_theorem hk hu
  have hd : k₂ ∣ k := ⟨k₁, by rw [hsplit, Nat.mul_comm]⟩
  have he2 : (r + k₂ * t) ^ totient k % k₂ = 1 % k₂ := by
    rw [← Nat.mod_mod_of_dvd _ hd, he, Nat.mod_mod_of_dvd _ hd]
  have hr2 : r ^ totient k % k₂ = 1 % k₂ := by
    rw [Nat.pow_mod, ← Nat.add_mul_mod_self_left r k₂ t, ← Nat.pow_mod]; exact he2
  have hmod2 : r ^ (n + totient k) % k₂ = r ^ n % k₂ := by
    rw [Nat.pow_add, Nat.mul_mod, hr2, ← Nat.mul_mod, Nat.mul_one]
  have := mod_mul_of_coprime h12 hmod1 hmod2
  rwa [← hsplit] at this

end OeisA000670
