/-
  OEIS A000670 / A354242 / A354253 — Peter Bala's modular periodicity conjecture (Jul 2022)

  Conjecture (OEIS A000670, A354242, A354253, P. Bala, Jul 07–08 2022):
    "Let k be a positive integer. The sequence obtained by reducing a(n) modulo k
     is eventually periodic with the period dividing phi(k) = A000010(k)."
    "More generally, we conjecture that the same property holds for integer
     sequences having an e.g.f. of the form G(exp(x) - 1), where G(x) is an
     integral power series."

  If  G(u) = Σ_j g_j u^j  with g_j ∈ ℤ, then since
      (exp(x) - 1)^j = j! Σ_n S2(n, j) x^n / n!,
  the sequence with e.g.f. G(exp(x) - 1) is
      a(n) = Σ_{j=0..n} g_j · j! · S2(n, j)          (`egf g n` below).

  Main results (pure Lean 4 core, no Mathlib, no `sorry`):
  * `bala_general`            : ∀ g k, k ≥ 1 → ∀ n ≥ k, a(n + φ(k)) ≡ a(n) (mod k)
  * `bala_general_conjecture` : ∃ q, LeastEventualPeriod (a(·) mod k) q ∧ q ∣ φ(k)
  * `fubini_zero`, `fubini_succ`, `fubini_unique_of_rec`: equivalence with the
    combinatorial weak-order recurrence F(0) = 1, F(n+1) = Σ_{m=0..n} C(n+1, m) F(m)
  * specializations to A000670 (Fubini numbers), A354242 and A354253.
-/
import OeisA000670.EulerTotient
import OeisA000670.StirlingFubini

namespace OeisA000670

/-! ## The general sequence with e.g.f. `G(exp(x) - 1)` -/

/-- `egf g n = Σ_{j=0..n} g j · j! · S2(n, j)`: the `n`-th coefficient (times `n!`)
  of `G(exp(x) - 1)` where `G(u) = Σ_j g j · u^j`. -/
def egf (g : Nat → Int) (n : Nat) : Int :=
  isum (fun j => g j * surj n j) (n + 1)

/-- Terms with `j ≥ k` vanish modulo `k` because `k ∣ j!`. -/
theorem isum_trunc (g : Nat → Int) {k : Nat} (hk : 1 ≤ k) (m : Nat) :
    ∀ d, MEq k (isum (fun j => g j * surj m j) (k + d)) (isum (fun j => g j * surj m j) k)
  | 0 => MEq.refl k _
  | d + 1 => by
    have hz : MEq k (g (k + d) * surj m (k + d)) 0 := by
      apply MEq.zero_of_dvd
      apply Int.dvd_trans _ (Int.dvd_mul_left _ _)
      unfold surj
      exact Int.natCast_dvd_natCast.2
        (Nat.dvd_trans (dvd_fact hk (by omega)) (Nat.dvd_mul_right _ _))
    have := MEq.add (isum_trunc g hk m d) hz
    rw [Int.add_zero] at this
    rw [← Nat.add_assoc, isum_succ]
    exact this

theorem egf_meq_trunc (g : Nat → Int) {k : Nat} (hk : 1 ≤ k) {m : Nat} (hm : k ≤ m) :
    MEq k (egf g m) (isum (fun j => g j * surj m j) k) := by
  unfold egf
  have h := isum_trunc g hk m (m + 1 - k)
  rwa [show k + (m + 1 - k) = m + 1 by omega] at h

/-- **Peter Bala's general conjecture, congruence form.**
  For every integer sequence `g` (the coefficients of `G`), every `k ≥ 1`
  and every `n ≥ k`:  `a(n + φ(k)) ≡ a(n) (mod k)`. -/
theorem bala_general_meq (g : Nat → Int) {k : Nat} (hk : 1 ≤ k) {n : Nat} (hn : k ≤ n) :
    MEq k (egf g (n + totient k)) (egf g n) := by
  have h1 := egf_meq_trunc g hk (m := n + totient k) (by omega)
  have h2 := egf_meq_trunc g hk (m := n) hn
  have h3 : MEq k (isum (fun j => g j * surj (n + totient k) j) k)
      (isum (fun j => g j * surj n j) k) :=
    MEq.isum (fun j _ => MEq.mul_left _ (surj_periodic hk (j + 1) j (by omega) n hn))
  exact h1.trans (h3.trans h2.symm)

theorem bala_general (g : Nat → Int) {k : Nat} (hk : 1 ≤ k) {n : Nat} (hn : k ≤ n) :
    egf g (n + totient k) % (k : Int) = egf g n % (k : Int) :=
  (bala_general_meq g hk hn).to_emod

/-! ## Eventual periods -/

/-- `p` is an eventual period of `a`. -/
def EventualPeriod {α : Type} (a : Nat → α) (p : Nat) : Prop :=
  ∃ N, ∀ n, N ≤ n → a (n + p) = a n

/-- `q` is the least positive eventual period of `a`. -/
def LeastEventualPeriod {α : Type} (a : Nat → α) (q : Nat) : Prop :=
  0 < q ∧ EventualPeriod a q ∧ ∀ s, 0 < s → s < q → ¬ EventualPeriod a s

theorem EventualPeriod.iterate {α : Type} {a : Nat → α} {q N : Nat}
    (h : ∀ n, N ≤ n → a (n + q) = a n) : ∀ m n, N ≤ n → a (n + q * m) = a n
  | 0, n, _ => by simp
  | m + 1, n, hn => by
    rw [Nat.mul_succ, ← Nat.add_assoc, h (n + q * m) (by omega)]
    exact EventualPeriod.iterate h m n hn

/-- The least eventual period divides every eventual period. -/
theorem LeastEventualPeriod.dvd {α : Type} {a : Nat → α} {p q : Nat}
    (hq : LeastEventualPeriod a q) (hp : EventualPeriod a p) : q ∣ p := by
  obtain ⟨hqpos, ⟨Nq, hNq⟩, hmin⟩ := hq
  obtain ⟨Np, hNp⟩ := hp
  have hs : EventualPeriod a (p % q) := by
    refine ⟨Nq + Np, fun n hn => ?_⟩
    have hdecomp : n + p = n + p % q + q * (p / q) := by
      have := Nat.mod_add_div p q; omega
    calc a (n + p % q) = a (n + p % q + q * (p / q)) :=
          (EventualPeriod.iterate hNq (p / q) (n + p % q) (by omega)).symm
      _ = a (n + p) := by rw [← hdecomp]
      _ = a n := hNp n (by omega)
  by_cases h0 : p % q = 0
  · exact Nat.dvd_of_mod_eq_zero h0
  · exfalso
    exact hmin (p % q) (by omega) (Nat.mod_lt _ hqpos) hs

/-- Uniqueness of the least positive eventual period. -/
theorem LeastEventualPeriod.unique {α : Type} {a : Nat → α} {q₁ q₂ : Nat}
    (h₁ : LeastEventualPeriod a q₁) (h₂ : LeastEventualPeriod a q₂) : q₁ = q₂ :=
  Nat.dvd_antisymm (h₁.dvd h₂.2.1) (h₂.dvd h₁.2.1)

private theorem exists_leastEventualPeriod_aux {α : Type} (a : Nat → α) :
    ∀ P p, p ≤ P → 0 < p → EventualPeriod a p → ∃ q, LeastEventualPeriod a q
  | 0, _, hpP, hp0, _ => absurd hp0 (by omega)
  | P + 1, p, hpP, hp0, hp => by
    by_cases h : ∃ s, 0 < s ∧ s < p ∧ EventualPeriod a s
    · obtain ⟨s, hs0, hsp, hs⟩ := h
      exact exists_leastEventualPeriod_aux a P s (by omega) hs0 hs
    · exact ⟨p, hp0, hp, fun s hs0 hsp hs => h ⟨s, hs0, hsp, hs⟩⟩

/-- Every sequence with a positive eventual period `p` possesses a (unique) least
  positive eventual period `q`, and `q ∣ p`. -/
theorem exists_leastEventualPeriod {α : Type} {a : Nat → α} {p : Nat}
    (hp0 : 0 < p) (hp : EventualPeriod a p) :
    ∃ q, LeastEventualPeriod a q ∧ q ∣ p := by
  obtain ⟨q, hq⟩ := exists_leastEventualPeriod_aux a p p (Nat.le_refl p) hp0 hp
  exact ⟨q, hq, hq.dvd hp⟩

/-- **Peter Bala's general conjecture, period form**: `(a(n) mod k)` is eventually
  periodic with period `φ(k)`, hence it has a least positive eventual period `q`
  dividing `φ(k)`. -/
theorem bala_general_eventualPeriod (g : Nat → Int) {k : Nat} (hk : 1 ≤ k) :
    EventualPeriod (fun n => egf g n % (k : Int)) (totient k) :=
  ⟨k, fun _ hn => bala_general g hk hn⟩

theorem bala_general_period_dvd (g : Nat → Int) {k q : Nat} (hk : 1 ≤ k)
    (hq : LeastEventualPeriod (fun n => egf g n % (k : Int)) q) : q ∣ totient k :=
  hq.dvd (bala_general_eventualPeriod g hk)

theorem bala_general_conjecture (g : Nat → Int) {k : Nat} (hk : 1 ≤ k) :
    ∃ q, LeastEventualPeriod (fun n => egf g n % (k : Int)) q ∧ q ∣ totient k :=
  exists_leastEventualPeriod (totient_pos hk) (bala_general_eventualPeriod g hk)

/-! ## Natural-number sequences: A000670, A354242, A354253 -/

/-- `nsum f m = Σ_{i < m} f i` over `Nat`. -/
def nsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => nsum f m + f m

theorem nsum_cast (f : Nat → Nat) :
    ∀ m, ((nsum f m : Nat) : Int) = isum (fun i => (f i : Int)) m
  | 0 => rfl
  | m + 1 => by
    simp only [nsum, isum_succ, Int.natCast_add, nsum_cast f m]

/-- Stirling transform with natural coefficients `c`:
  `Σ_{j=0..n} c j · j! · S2(n, j)` (e.g.f. `C(exp(x) - 1)`). -/
def stirlingTransform (c : Nat → Nat) (n : Nat) : Nat :=
  nsum (fun j => c j * (fact j * stirling2 n j)) (n + 1)

theorem stirlingTransform_cast (c : Nat → Nat) (n : Nat) :
    ((stirlingTransform c n : Nat) : Int) = egf (fun j => (c j : Int)) n := by
  unfold stirlingTransform egf surj
  rw [nsum_cast]
  apply isum_congr
  intro i _
  push_cast
  rfl

theorem stirlingTransform_periodic (c : Nat → Nat) {k : Nat} (hk : 1 ≤ k) {n : Nat}
    (hn : k ≤ n) : stirlingTransform c (n + totient k) % k = stirlingTransform c n % k := by
  apply MEq.to_nat_mod
  rw [stirlingTransform_cast, stirlingTransform_cast]
  exact bala_general_meq _ hk hn

theorem stirlingTransform_period_dvd (c : Nat → Nat) {k q : Nat} (hk : 1 ≤ k)
    (hq : LeastEventualPeriod (fun n => stirlingTransform c n % k) q) : q ∣ totient k :=
  hq.dvd ⟨k, fun _ hn => stirlingTransform_periodic c hk hn⟩

theorem stirlingTransform_conjecture (c : Nat → Nat) {k : Nat} (hk : 1 ≤ k) :
    ∃ q, LeastEventualPeriod (fun n => stirlingTransform c n % k) q ∧ q ∣ totient k :=
  exists_leastEventualPeriod (totient_pos hk) ⟨k, fun _ hn => stirlingTransform_periodic c hk hn⟩

/-- **OEIS A000670** (Fubini numbers / ordered Bell numbers):
  `a(n) = Σ_{j=0..n} j! · S2(n, j)`, e.g.f. `1/(2 - exp(x)) = Σ_j (exp(x) - 1)^j`. -/
def fubini (n : Nat) : Nat := stirlingTransform (fun _ => 1) n

/-- **OEIS A354242**: e.g.f. `1/sqrt(5 - 4 exp(x)) = Σ_j C(2j, j) (exp(x) - 1)^j`. -/
def a354242 (n : Nat) : Nat := stirlingTransform (fun j => binom (2 * j) j) n

/-- **OEIS A354253**: e.g.f. `1/sqrt(9 - 8 exp(x)) = Σ_j C(2j, j) (2 (exp(x) - 1))^j`. -/
def a354253 (n : Nat) : Nat := stirlingTransform (fun j => 2 ^ j * binom (2 * j) j) n

theorem fubini_first_terms :
    (List.range 12).map fubini =
      [1, 1, 3, 13, 75, 541, 4683, 47293, 545835, 7087261, 102247563, 1622632573] := by
  decide

theorem a354242_first_terms :
    (List.range 10).map a354242 =
      [1, 2, 14, 158, 2486, 50222, 1239254, 36126638, 1214933846, 46299580142] := by
  decide

theorem a354253_first_terms :
    (List.range 9).map a354253 =
      [1, 4, 52, 1108, 32980, 1261204, 58928212, 3253363348, 207225008980] := by
  decide

/-- Bala's example on A000670: modulo 16 we get [1, 1, 3, 13, 11, 13, 11, 13, 11, 13, ...]. -/
theorem fubini_mod16_example :
    (List.range 12).map (fun n => fubini n % 16) =
      [1, 1, 3, 13, 11, 13, 11, 13, 11, 13, 11, 13] := by
  decide

/-- Bala's example on A354253: modulo 7 we get [1, 4, 3, 2, 3, 0, 0, 4, 3, ...]. -/
theorem a354253_mod7_example :
    (List.range 9).map (fun n => a354253 n % 7) = [1, 4, 3, 2, 3, 0, 0, 4, 3] := by
  decide

/-- **Bala's conjecture for OEIS A000670.** -/
theorem bala_A000670 {k : Nat} (hk : 1 ≤ k) {n : Nat} (hn : k ≤ n) :
    fubini (n + totient k) % k = fubini n % k :=
  stirlingTransform_periodic _ hk hn

theorem bala_A000670_period_dvd {k q : Nat} (hk : 1 ≤ k)
    (hq : LeastEventualPeriod (fun n => fubini n % k) q) : q ∣ totient k :=
  stirlingTransform_period_dvd _ hk hq

theorem bala_A000670_conjecture {k : Nat} (hk : 1 ≤ k) :
    ∃ q, LeastEventualPeriod (fun n => fubini n % k) q ∧ q ∣ totient k :=
  stirlingTransform_conjecture _ hk

/-- **Bala's conjecture for OEIS A354242.** -/
theorem bala_A354242 {k : Nat} (hk : 1 ≤ k) {n : Nat} (hn : k ≤ n) :
    a354242 (n + totient k) % k = a354242 n % k :=
  stirlingTransform_periodic _ hk hn

theorem bala_A354242_period_dvd {k q : Nat} (hk : 1 ≤ k)
    (hq : LeastEventualPeriod (fun n => a354242 n % k) q) : q ∣ totient k :=
  stirlingTransform_period_dvd _ hk hq

theorem bala_A354242_conjecture {k : Nat} (hk : 1 ≤ k) :
    ∃ q, LeastEventualPeriod (fun n => a354242 n % k) q ∧ q ∣ totient k :=
  stirlingTransform_conjecture _ hk

/-- **Bala's conjecture for OEIS A354253.** -/
theorem bala_A354253 {k : Nat} (hk : 1 ≤ k) {n : Nat} (hn : k ≤ n) :
    a354253 (n + totient k) % k = a354253 n % k :=
  stirlingTransform_periodic _ hk hn

theorem bala_A354253_period_dvd {k q : Nat} (hk : 1 ≤ k)
    (hq : LeastEventualPeriod (fun n => a354253 n % k) q) : q ∣ totient k :=
  stirlingTransform_period_dvd _ hk hq

theorem bala_A354253_conjecture {k : Nat} (hk : 1 ≤ k) :
    ∃ q, LeastEventualPeriod (fun n => a354253 n % k) q ∧ q ∣ totient k :=
  stirlingTransform_conjecture _ hk

/-! ## Equivalence with the combinatorial weak-order recurrence of A000670 -/

theorem stirling2_eq_zero_of_lt : ∀ {n j : Nat}, n < j → stirling2 n j = 0
  | 0, _ + 1, _ => rfl
  | n + 1, j + 1, h => by
    rw [stirling2_succ_succ, stirling2_eq_zero_of_lt (by omega), stirling2_eq_zero_of_lt (by omega)]
    simp

theorem nsum_succ (f : Nat → Nat) (m : Nat) : nsum f (m + 1) = nsum f m + f m := rfl

theorem nsum_shift (f : Nat → Nat) :
    ∀ m, nsum f (m + 1) = f 0 + nsum (fun i => f (i + 1)) m
  | 0 => by simp [nsum]
  | m + 1 => by rw [nsum_succ, nsum_shift f m, nsum_succ]; omega

theorem nsum_add (f g : Nat → Nat) :
    ∀ m, nsum (fun i => f i + g i) m = nsum f m + nsum g m
  | 0 => rfl
  | m + 1 => by rw [nsum_succ, nsum_succ, nsum_succ, nsum_add f g m]; omega

theorem nsum_mul_left (c : Nat) (f : Nat → Nat) :
    ∀ m, nsum (fun i => c * f i) m = c * nsum f m
  | 0 => by simp [nsum]
  | m + 1 => by rw [nsum_succ, nsum_succ, nsum_mul_left c f m, Nat.mul_add]

theorem nsum_congr {f g : Nat → Nat} :
    ∀ {m}, (∀ i, i < m → f i = g i) → nsum f m = nsum g m
  | 0, _ => rfl
  | m + 1, h => by rw [nsum_succ, nsum_succ, nsum_congr (fun i hi => h i (by omega)), h m (by omega)]

theorem nsum_zero_fun : ∀ m, nsum (fun _ => 0) m = 0
  | 0 => rfl
  | m + 1 => by rw [nsum_succ, nsum_zero_fun m]

theorem stirling2_conv : ∀ n j : Nat,
    stirling2 (n + 1) (j + 1) = nsum (fun m => binom n m * stirling2 m j) (n + 1)
  | 0, 0 => rfl
  | 0, _ + 1 => by simp [nsum, stirling2]
  | n + 1, 0 => by
    have ih := stirling2_conv n 0
    rw [stirling2_succ_succ (n + 1) 0]
    simp only [Nat.zero_add, Nat.one_mul]
    have h0 : stirling2 (n + 1) 0 = 0 := rfl
    rw [h0, Nat.add_zero, ih]
    rw [nsum_shift (fun m => binom (n + 1) m * stirling2 m 0), binom_zero_right]
    have hz1 : nsum (fun m => binom (n + 1) (m + 1) * stirling2 (m + 1) 0) (n + 1) = 0 := by
      rw [nsum_congr (g := fun _ => 0) (fun _ _ => by simp [stirling2])]; exact nsum_zero_fun _
    rw [nsum_shift (fun m => binom n m * stirling2 m 0), binom_zero_right]
    have hz2 : nsum (fun m => binom n (m + 1) * stirling2 (m + 1) 0) n = 0 := by
      rw [nsum_congr (g := fun _ => 0) (fun _ _ => by simp [stirling2])]; exact nsum_zero_fun _
    rw [hz1, hz2]
  | n + 1, j + 1 => by
    have ih1 := stirling2_conv n (j + 1)
    have ih2 := stirling2_conv n j
    rw [nsum_shift (fun m => binom (n + 1) m * stirling2 m (j + 1))]
    have hz0 : binom (n + 1) 0 * stirling2 0 (j + 1) = 0 := by simp [stirling2]
    rw [hz0, Nat.zero_add]
    have hsplit : nsum (fun m => binom (n + 1) (m + 1) * stirling2 (m + 1) (j + 1)) (n + 1) =
        nsum (fun m => binom n m * stirling2 (m + 1) (j + 1)) (n + 1) +
        nsum (fun m => binom n (m + 1) * stirling2 (m + 1) (j + 1)) (n + 1) := by
      rw [← nsum_add]
      exact nsum_congr (fun _ _ => by rw [binom_succ_succ, Nat.add_mul])
    have hsecond : nsum (fun m => binom n (m + 1) * stirling2 (m + 1) (j + 1)) (n + 1) =
        nsum (fun m => binom n m * stirling2 m (j + 1)) (n + 1) := by
      rw [nsum_succ, binom_eq_zero_of_lt (by omega), Nat.zero_mul, Nat.add_zero]
      rw [nsum_shift (fun m => binom n m * stirling2 m (j + 1))]
      simp [stirling2]
    have hfirst : nsum (fun m => binom n m * stirling2 (m + 1) (j + 1)) (n + 1) =
        (j + 1) * nsum (fun m => binom n m * stirling2 m (j + 1)) (n + 1) +
        nsum (fun m => binom n m * stirling2 m j) (n + 1) := by
      rw [← nsum_mul_left, ← nsum_add]
      apply nsum_congr
      intro m _
      rw [stirling2_succ_succ]
      grind
    rw [hsplit, hfirst, hsecond, ← ih1, ← ih2, stirling2_succ_succ (n + 1) (j + 1)]
    grind

def surjNat (n j : Nat) : Nat := fact j * stirling2 n j

theorem surjNat_conv : ∀ n j : Nat,
    surjNat (n + 1) (j + 1) = nsum (fun m => binom (n + 1) m * surjNat m j) (n + 1)
  | n, 0 => by
    have hc := stirling2_conv n 0
    unfold surjNat
    rw [fact_succ, fact, Nat.mul_one, Nat.one_mul]
    rw [nsum_shift (fun m => binom (n + 1) m * (1 * stirling2 m 0)), binom_zero_right]
    have hz : nsum (fun m => binom (n + 1) (m + 1) * (1 * stirling2 (m + 1) 0)) n = 0 := by
      rw [nsum_congr (g := fun _ => 0) (fun _ _ => by simp [stirling2])]; exact nsum_zero_fun _
    rw [hz, Nat.add_zero]
    rw [hc, nsum_shift (fun m => binom n m * stirling2 m 0), binom_zero_right]
    have hz2 : nsum (fun m => binom n (m + 1) * stirling2 (m + 1) 0) n = 0 := by
      rw [nsum_congr (g := fun _ => 0) (fun _ _ => by simp [stirling2])]; exact nsum_zero_fun _
    rw [hz2, Nat.add_zero]; rfl
  | 0, _ + 1 => by simp [nsum, surjNat, stirling2]
  | n + 1, j + 1 => by
    have ih := surjNat_conv n j
    have hA : surjNat (n + 2) (j + 2) =
        (j + 2) * nsum (fun m => binom (n + 1) m * surjNat m (j + 1)) (n + 2) := by
      unfold surjNat
      rw [fact_succ (j + 1), stirling2_conv (n + 1) (j + 1), ← nsum_mul_left, ← nsum_mul_left]
      exact nsum_congr (fun _ _ => by grind)
    rw [nsum_shift (fun m => binom (n + 2) m * surjNat m (j + 1))]
    have hz0 : binom (n + 2) 0 * surjNat 0 (j + 1) = 0 := by simp [surjNat, stirling2]
    rw [hz0, Nat.zero_add]
    have hsplit : nsum (fun m => binom (n + 2) (m + 1) * surjNat (m + 1) (j + 1)) (n + 1) =
        nsum (fun m => binom (n + 1) (m + 1) * surjNat (m + 1) (j + 1)) (n + 1) +
        nsum (fun m => binom (n + 1) m * surjNat (m + 1) (j + 1)) (n + 1) := by
      rw [← nsum_add]
      exact nsum_congr (fun _ _ => by rw [binom_succ_succ, Nat.add_mul]; omega)
    have h1 : nsum (fun m => binom (n + 1) (m + 1) * surjNat (m + 1) (j + 1)) (n + 1) =
        nsum (fun m => binom (n + 1) m * surjNat m (j + 1)) (n + 2) := by
      rw [nsum_shift (fun m => binom (n + 1) m * surjNat m (j + 1))]
      simp [surjNat, stirling2]
    have h2 : nsum (fun m => binom (n + 1) m * surjNat (m + 1) (j + 1)) (n + 1) =
        (j + 1) * nsum (fun m => binom (n + 1) m * surjNat m (j + 1)) (n + 1) +
        (j + 1) * nsum (fun m => binom (n + 1) m * surjNat m j) (n + 1) := by
      rw [← nsum_mul_left, ← nsum_mul_left, ← nsum_add]
      apply nsum_congr
      intro m _
      unfold surjNat
      rw [fact_succ, stirling2_succ_succ]
      grind
    rw [hsplit, h1, h2, ← ih]
    rw [nsum_succ (fun m => binom (n + 1) m * surjNat m (j + 1)) (n + 1), binom_self]
    rw [hA, nsum_succ (fun m => binom (n + 1) m * surjNat m (j + 1)) (n + 1), binom_self]
    grind

theorem nsum_swap (f : Nat → Nat → Nat) :
    ∀ J M, nsum (fun j => nsum (fun m => f j m) M) J = nsum (fun m => nsum (fun j => f j m) J) M
  | 0, M => ((nsum_congr (g := fun _ => 0) (fun _ _ => rfl)).trans (nsum_zero_fun M)).symm
  | J + 1, M => by
    rw [nsum_succ, nsum_swap f J M, ← nsum_add]
    exact nsum_congr (fun _ _ => rfl)

theorem nsum_surjNat_extend (m : Nat) :
    ∀ d, nsum (fun j => surjNat m j) (m + 1 + d) = nsum (fun j => surjNat m j) (m + 1)
  | 0 => rfl
  | d + 1 => by
    rw [← Nat.add_assoc, nsum_succ, nsum_surjNat_extend m d]
    have hz : surjNat m (m + 1 + d) = 0 := by
      unfold surjNat
      rw [stirling2_eq_zero_of_lt (by omega), Nat.mul_zero]
    rw [hz, Nat.add_zero]

theorem fubini_zero : fubini 0 = 1 := rfl

/-- **Combinatorial recurrence of OEIS A000670**:
  `F(n + 1) = Σ_{m=0..n} C(n + 1, m) · F(m)`. -/
theorem fubini_succ (n : Nat) :
    fubini (n + 1) = nsum (fun m => binom (n + 1) m * fubini m) (n + 1) := by
  have hf : ∀ k, fubini k = nsum (fun j => surjNat k j) (k + 1) := by
    intro k
    unfold fubini stirlingTransform surjNat
    exact nsum_congr (fun _ _ => Nat.one_mul _)
  rw [hf (n + 1), nsum_shift (fun j => surjNat (n + 1) j)]
  have hz0 : surjNat (n + 1) 0 = 0 := by simp [surjNat, stirling2]
  rw [hz0, Nat.zero_add]
  have hconv : nsum (fun j => surjNat (n + 1) (j + 1)) (n + 1) =
      nsum (fun j => nsum (fun m => binom (n + 1) m * surjNat m j) (n + 1)) (n + 1) :=
    nsum_congr (fun j _ => surjNat_conv n j)
  rw [hconv, nsum_swap]
  apply nsum_congr
  intro m hm
  rw [nsum_mul_left, hf m]
  have hext := nsum_surjNat_extend m (n - m)
  rw [show m + 1 + (n - m) = n + 1 by omega] at hext
  rw [hext]

private theorem fubini_unique_aux (F : Nat → Nat) (h0 : F 0 = 1)
    (hs : ∀ n, F (n + 1) = nsum (fun m => binom (n + 1) m * F m) (n + 1)) :
    ∀ N n, n ≤ N → F n = fubini n
  | 0, n, hn => by
    have : n = 0 := by omega
    subst this; exact h0
  | N + 1, 0, _ => h0
  | N + 1, n + 1, hn => by
    rw [hs n, fubini_succ n]
    exact nsum_congr (fun m hm => by
      rw [fubini_unique_aux F h0 hs N m (by omega)])

/-- Any sequence satisfying the weak-order recurrence `F(0) = 1` and
  `F(n + 1) = Σ_{m=0..n} C(n + 1, m) · F(m)` agrees with `fubini` for all `n`. -/
theorem fubini_unique_of_rec (F : Nat → Nat) (h0 : F 0 = 1)
    (hs : ∀ n, F (n + 1) = nsum (fun m => binom (n + 1) m * F m) (n + 1)) (n : Nat) :
    F n = fubini n :=
  fubini_unique_aux F h0 hs n n (Nat.le_refl n)

end OeisA000670

#print axioms OeisA000670.pow_add_totient_mod
#print axioms OeisA000670.bala_general
#print axioms OeisA000670.bala_general_conjecture
#print axioms OeisA000670.bala_A000670
#print axioms OeisA000670.bala_A000670_conjecture
#print axioms OeisA000670.bala_A354242_conjecture
#print axioms OeisA000670.bala_A354253_conjecture
#print axioms OeisA000670.fubini_succ
#print axioms OeisA000670.fubini_first_terms
