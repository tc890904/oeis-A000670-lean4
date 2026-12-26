/-
  OeisA000670.StirlingFubini

  Factorials, binomials, Stirling numbers of the second kind, the surjection
  numbers `surj n j = j! * S2(n, j)`, and the key identity

      j ^ n = Σ_{i=0..j} binom(j, i) * surj(n, i)        (count maps by image)

  from which we deduce, by strong induction on `j`, that for every `k ≥ 1`

      surj(n + φ(k), j) ≡ surj(n, j)   (mod k)    for all n ≥ k.
-/
import OeisA000670.EulerTotient

namespace OeisA000670

/-! ## Combinatorial numbers -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Stirling numbers of the second kind (OEIS A008277 / A048993). -/
def stirling2 : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stirling2 n (k + 1) + stirling2 n k

theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl
theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by cases n <;> rfl
theorem binom_succ_succ (n k : Nat) : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl
theorem stirling2_succ_succ (n k : Nat) :
    stirling2 (n + 1) (k + 1) = (k + 1) * stirling2 n (k + 1) + stirling2 n k := rfl

theorem binom_eq_zero_of_lt : ∀ {n k : Nat}, n < k → binom n k = 0
  | 0, 0, h => absurd h (by omega)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (by omega)
  | n + 1, k + 1, h => by
    rw [binom_succ_succ, binom_eq_zero_of_lt (n := n) (k := k) (by omega),
      binom_eq_zero_of_lt (n := n) (k := k + 1) (by omega)]

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by rw [binom_succ_succ, binom_self n, binom_eq_zero_of_lt (by omega)]

theorem succ_mul_binom : ∀ n k : Nat, (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k
  | 0, 0 => rfl
  | 0, k + 1 => by
    rw [binom_succ_succ, binom_eq_zero_of_lt (n := 0) (k := k + 1) (by omega),
      binom_eq_zero_of_lt (n := 0) (k := k + 2) (by omega)]
    simp
  | n + 1, 0 => by
    have ih := succ_mul_binom n 0
    rw [binom_succ_succ (n + 1) 0, binom_zero_right]
    rw [binom_zero_right] at ih
    omega
  | n + 1, k + 1 => by
    have ih1 := succ_mul_binom n k
    have ih2 := succ_mul_binom n (k + 1)
    have hB := binom_succ_succ n k
    rw [binom_succ_succ (n + 1) (k + 1)]
    grind

/-- `(i+1) * C(j, i+1) + i * C(j, i) = j * C(j, i)`. -/
theorem key_binom : ∀ j i : Nat, (i + 1) * binom j (i + 1) + i * binom j i = j * binom j i
  | 0, 0 => rfl
  | 0, i + 1 => by
    rw [binom_eq_zero_of_lt (n := 0) (k := i + 1) (by omega),
      binom_eq_zero_of_lt (n := 0) (k := i + 2) (by omega)]
    simp
  | j + 1, 0 => by
    rw [succ_mul_binom j 0, binom_zero_right, binom_zero_right]
    omega
  | j + 1, i + 1 => by
    rw [succ_mul_binom j (i + 1), succ_mul_binom j i, binom_succ_succ j i, Nat.mul_add]
    omega

theorem dvd_fact : ∀ {k j : Nat}, 1 ≤ k → k ≤ j → k ∣ fact j
  | _, 0, h1, h2 => absurd h2 (by omega)
  | k, j + 1, h1, h2 => by
    rw [fact_succ]
    by_cases hk : k = j + 1
    · subst hk; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (dvd_fact h1 (by omega)) (Nat.dvd_mul_left _ _)

/-! ## Finite sums over `Int` -/

/-- `isum f m = Σ_{i < m} f i`. -/
def isum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | m + 1 => isum f m + f m

theorem isum_succ (f : Nat → Int) (m : Nat) : isum f (m + 1) = isum f m + f m := rfl

theorem isum_shift (f : Nat → Int) :
    ∀ m, isum f (m + 1) = f 0 + isum (fun i => f (i + 1)) m
  | 0 => by simp [isum]
  | m + 1 => by
    rw [isum_succ, isum_shift f m, isum_succ]
    omega

theorem isum_add (f g : Nat → Int) :
    ∀ m, isum (fun i => f i + g i) m = isum f m + isum g m
  | 0 => by simp [isum]
  | m + 1 => by
    rw [isum_succ, isum_succ, isum_succ, isum_add f g m]
    omega

theorem isum_mul_left (c : Int) (f : Nat → Int) :
    ∀ m, isum (fun i => c * f i) m = c * isum f m
  | 0 => by simp [isum]
  | m + 1 => by
    rw [isum_succ, isum_succ, isum_mul_left c f m, Int.mul_add]

theorem isum_congr {f g : Nat → Int} :
    ∀ {m}, (∀ i, i < m → f i = g i) → isum f m = isum g m
  | 0, _ => rfl
  | m + 1, h => by
    rw [isum_succ, isum_succ, isum_congr (fun i hi => h i (by omega)), h m (by omega)]

theorem isum_zero_fun : ∀ m, isum (fun _ => 0) m = 0
  | 0 => rfl
  | m + 1 => by rw [isum_succ, isum_zero_fun m]; rfl

/-! ## Congruences as divisibility in `Int` -/

/-- `MEq k a b` means `a ≡ b (mod k)`. -/
def MEq (k : Nat) (a b : Int) : Prop := (k : Int) ∣ a - b

theorem MEq.refl (k : Nat) (a : Int) : MEq k a a := by
  unfold MEq; rw [Int.sub_self]; exact Int.dvd_zero _

theorem MEq.symm {k : Nat} {a b : Int} (h : MEq k a b) : MEq k b a := by
  unfold MEq at *
  have : b - a = -(a - b) := by omega
  rw [this]; exact Int.dvd_neg.2 h

theorem MEq.trans {k : Nat} {a b c : Int} (h₁ : MEq k a b) (h₂ : MEq k b c) : MEq k a c := by
  unfold MEq at *
  have : a - c = (a - b) + (b - c) := by omega
  rw [this]; exact Int.dvd_add h₁ h₂

theorem MEq.add {k : Nat} {a b c d : Int} (h₁ : MEq k a b) (h₂ : MEq k c d) :
    MEq k (a + c) (b + d) := by
  unfold MEq at *
  have : a + c - (b + d) = (a - b) + (c - d) := by omega
  rw [this]; exact Int.dvd_add h₁ h₂

theorem MEq.sub {k : Nat} {a b c d : Int} (h₁ : MEq k a b) (h₂ : MEq k c d) :
    MEq k (a - c) (b - d) := by
  unfold MEq at *
  have : a - c - (b - d) = (a - b) - (c - d) := by omega
  rw [this]; exact Int.dvd_sub h₁ h₂

theorem MEq.mul_left {k : Nat} (c : Int) {a b : Int} (h : MEq k a b) :
    MEq k (c * a) (c * b) := by
  unfold MEq at *
  rw [← Int.mul_sub]
  exact Int.dvd_trans h (Int.dvd_mul_left _ _)

theorem MEq.zero_of_dvd {k : Nat} {a : Int} (h : (k : Int) ∣ a) : MEq k a 0 := by
  unfold MEq; rw [Int.sub_zero]; exact h

theorem MEq.isum {k : Nat} {f g : Nat → Int} :
    ∀ {m}, (∀ i, i < m → MEq k (f i) (g i)) → MEq k (isum f m) (isum g m)
  | 0, _ => MEq.refl k 0
  | m + 1, h => by
    rw [isum_succ, isum_succ]
    exact MEq.add (MEq.isum (fun i hi => h i (by omega))) (h m (by omega))

theorem MEq.of_nat_mod {k a b : Nat} (h : a % k = b % k) : MEq k (a : Int) (b : Int) := by
  unfold MEq
  apply Int.dvd_of_emod_eq_zero
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.1
  rw [← Int.natCast_emod, ← Int.natCast_emod, h]

theorem MEq.to_emod {k : Nat} {a b : Int} (h : MEq k a b) : a % (k : Int) = b % (k : Int) :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h)

theorem MEq.to_nat_mod {k a b : Nat} (h : MEq k (a : Int) (b : Int)) : a % k = b % k := by
  have h2 := h.to_emod
  rw [← Int.natCast_emod, ← Int.natCast_emod] at h2
  exact Int.ofNat.inj h2

/-! ## Surjection numbers `surj n j = j! * S2(n, j)` -/

def surj (n j : Nat) : Int := ((fact j * stirling2 n j : Nat) : Int)

theorem surj_zero_zero : surj 0 0 = 1 := rfl

theorem surj_zero_succ (j : Nat) : surj 0 (j + 1) = 0 := by
  simp [surj, stirling2]

theorem surj_succ_zero (n : Nat) : surj (n + 1) 0 = 0 := by
  simp [surj, stirling2]

theorem surj_succ_succ (n j : Nat) :
    surj (n + 1) (j + 1) = ((j : Int) + 1) * (surj n (j + 1) + surj n j) := by
  unfold surj
  rw [fact_succ, stirling2_succ_succ]
  push_cast
  grind

/-- **Counting maps by their image**: `j ^ n = Σ_{i ≤ j} C(j, i) · i! · S2(n, i)`. -/
theorem pow_eq_sum_binom_surj : ∀ n j : Nat,
    (j : Int) ^ n = isum (fun i => (binom j i : Int) * surj n i) (j + 1)
  | 0, j => by
    rw [isum_shift]
    have h0 : isum (fun i => (binom j (i + 1) : Int) * surj 0 (i + 1)) j = 0 := by
      rw [isum_congr (g := fun _ => 0) (fun i _ => by simp [surj_zero_succ])]
      exact isum_zero_fun j
    simp only [h0, binom_zero_right, surj_zero_zero]
    simp
  | n + 1, j => by
    have e1 : isum (fun i => (i : Int) * (binom j i : Int) * surj n i) (j + 1) =
        isum (fun i => ((i : Int) + 1) * (binom j (i + 1) : Int) * surj n (i + 1)) j := by
      rw [isum_shift]
      simp
    have e2 : isum (fun i => ((i : Int) + 1) * (binom j (i + 1) : Int) * surj n i) (j + 1) =
        isum (fun i => ((i : Int) + 1) * (binom j (i + 1) : Int) * surj n i) j := by
      rw [isum_succ, binom_eq_zero_of_lt (by omega)]
      simp
    calc (j : Int) ^ (n + 1)
        = (j : Int) * isum (fun i => (binom j i : Int) * surj n i) (j + 1) := by
          rw [Int.pow_succ, pow_eq_sum_binom_surj n j, Int.mul_comm]
      _ = isum (fun i => (j : Int) * ((binom j i : Int) * surj n i)) (j + 1) :=
          (isum_mul_left _ _ _).symm
      _ = isum (fun i => (i : Int) * (binom j i : Int) * surj n i +
            ((i : Int) + 1) * (binom j (i + 1) : Int) * surj n i) (j + 1) := by
          apply isum_congr
          intro i _
          have hk := key_binom j i
          have hk' : ((i : Int) + 1) * (binom j (i + 1) : Int) + (i : Int) * (binom j i : Int) =
              (j : Int) * (binom j i : Int) := by exact_mod_cast hk
          grind
      _ = isum (fun i => (i : Int) * (binom j i : Int) * surj n i) (j + 1) +
          isum (fun i => ((i : Int) + 1) * (binom j (i + 1) : Int) * surj n i) (j + 1) :=
          isum_add _ _ _
      _ = isum (fun i => ((i : Int) + 1) * (binom j (i + 1) : Int) * surj n (i + 1)) j +
          isum (fun i => ((i : Int) + 1) * (binom j (i + 1) : Int) * surj n i) j := by
          rw [e1, e2]
      _ = isum (fun i => ((i : Int) + 1) * (binom j (i + 1) : Int) * surj n (i + 1) +
            ((i : Int) + 1) * (binom j (i + 1) : Int) * surj n i) j :=
          (isum_add _ _ _).symm
      _ = isum (fun i => (binom j (i + 1) : Int) * surj (n + 1) (i + 1)) j := by
          apply isum_congr
          intro i _
          rw [surj_succ_succ]
          grind
      _ = isum (fun i => (binom j i : Int) * surj (n + 1) i) (j + 1) := by
          rw [isum_shift (fun i => (binom j i : Int) * surj (n + 1) i)]
          simp [surj_succ_zero]

/-- `surj (n + φ(k)) j ≡ surj n j (mod k)` for all `n ≥ k`. -/
theorem surj_periodic {k : Nat} (hk : 1 ≤ k) :
    ∀ J j, j < J → ∀ n, k ≤ n → MEq k (surj (n + totient k) j) (surj n j)
  | 0, _, h, _, _ => absurd h (by omega)
  | J + 1, j, h, n, hn => by
    have dec : ∀ m, surj m j =
        (j : Int) ^ m - isum (fun i => (binom j i : Int) * surj m i) j := by
      intro m
      have := pow_eq_sum_binom_surj m j
      rw [isum_succ, binom_self] at this
      simp only [Int.natCast_one, Int.one_mul] at this
      omega
    rw [dec (n + totient k), dec n]
    apply MEq.sub
    · rw [← Int.natCast_pow, ← Int.natCast_pow]
      exact MEq.of_nat_mod (pow_add_totient_mod j hk hn)
    · apply MEq.isum
      intro i hi
      exact MEq.mul_left _ (surj_periodic hk J i (by omega) n hn)

end OeisA000670
