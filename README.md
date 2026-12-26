# Lean 4 proof of Peter Bala's modular periodicity conjecture (OEIS A000670, A354242, A354253)

Pure **Lean 4.36.0** core, so no Mathlib is needed. It has **no `sorry`** and no custom axioms.
`#print axioms` reports only `[propext, Classical.choice, Quot.sound]`.

## The conjecture (P. Bala, Jul 07–08 2022, on A000670 / A354242 / A354253)

> Let k be a positive integer. The sequence obtained by reducing a(n) modulo k is eventually
> periodic with the period dividing phi(k) = A000010(k). [...] More generally, we conjecture that
> the same property holds for integer sequences having an e.g.f. of the form G(exp(x) - 1),
> where G(x) is an integral power series.

If `G(u) = Σ g_j u^j` with `g_j ∈ ℤ`, then `(e^x − 1)^j = j! Σ_n S2(n,j) x^n/n!`. So the sequence is
`a(n) = Σ_{j=0..n} g_j · j! · S2(n,j)`. This is `egf g n` in the code.

## What is proved

| Lean theorem | Statement |
|---|---|
| `totient_pos` | for every `k ≥ 1`: `0 < φ(k)` |
| `pow_add_totient_mod` | for **every** base `r`, every `k ≥ 1`, every `n ≥ k`: `r^(n+φ(k)) ≡ r^n (mod k)` |
| `bala_general` | for every `g : ℕ → ℤ`, `k ≥ 1`, `n ≥ k`: `a(n+φ(k)) ≡ a(n) (mod k)` |
| `bala_general_conjecture` | `(a(n) mod k)` has a unique least positive eventual period `q`, and `q ∣ φ(k)` |
| `bala_A000670`, `bala_A000670_conjecture` | the same for the Fubini numbers A000670 |
| `fubini_zero`, `fubini_succ`, `fubini_unique_of_rec` | equivalence with the combinatorial recurrence `F(0)=1`, `F(n+1) = Σ_{m=0..n} C(n+1,m) F(m)` |
| `bala_A354242_conjecture`, `bala_A354253_conjecture` | the same for A354242 and A354253 |
| `*_first_terms`, `fubini_mod16_example`, `a354253_mod7_example` | kernel-checked (`decide`) agreement with OEIS data and Bala's examples |

The preperiod is at most `k`.

## Proof outline

1. **Truncation:** `k ∣ j!` for `j ≥ k`. So modulo `k`, only the terms `j < k` matter.
2. **Counting maps by image:** `j^n = Σ_{i ≤ j} C(j,i) · i! · S2(n,i)`. By strong induction on `j`, each
   `i! · S2(n,i)` is a ℤ-combination of powers `r^n`, so it inherits their periodicity.
3. **Generalized Euler congruence for every base:** this needs no prime factorization. Split `k = k₁k₂` with
   `k₁ ∣ r^k` and `gcd(r, k₂) = 1` by repeatedly dividing by `gcd(r, m)`. Modulo `k₁` both sides are `0`.
   Modulo `k₂`, use Euler's theorem on a unit lift `r + k₂t ≡ 1 (mod k₁)`. A pigeonhole argument gives this
   Chinese-remainder lift. Euler's theorem itself is proved by permuting the reduced residues.

## Files

- `OeisA000670/EulerTotient.lean`: totient (A000010), Euler's theorem, coprime splitting, the generalized Euler congruence
- `OeisA000670/StirlingFubini.lean`: factorials, binomials, Stirling numbers, the counting identity, periodicity of `j!·S2(n,j)`
- `OeisA000670.lean`: `egf`, Bala's general conjecture, A000670 / A354242 / A354253, eventual periods

## Build

```
lake build
```

## Literature note

The A000670 (Fubini) case already appears in the literature. B. Schreyer, *Rigged Horse Numbers and their Modular
Periodicity*, arXiv:2409.03799 (2024), shows eventual periodicity of (r-)Fubini numbers with period
dividing the Carmichael function λ(k), which is sharper than φ(k). This repository gives a machine-checked proof
of the general `G(exp(x) − 1)` statement and of the A354242 / A354253 cases. These are still marked as
conjectures on OEIS (as of Dec 2026).

Author: Ting-Chun Liao.
