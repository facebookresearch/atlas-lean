/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ModMinimizer
public import MathlibExt.Probability.IIDOrderProbability
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lower bound on the density of forward schemes

Over a finite nonempty alphabet `α`, a sampling scheme `f` with window size `w` and `k`-mer
length `k` maps each window of `w + k - 1` characters to the start `f W ∈ {0, …, w - 1}` of one
of its `w` `k`-mers. It is forward (`IsForward`) when the start selected in the second window of
every context of `w + k` characters is at least the start selected in the first window minus one,
and its density (`HasDensity`) is the limit of the expected fraction of selected `k`-mers on a
uniformly random string. These notions, and the computation of the density of a forward scheme as
the probability `uniformProb (w + k) (Charged f)` that a uniformly random context is charged, come
from `Domains.Biology.ComputationalBiology.ModMinimizer`.

For `k ≥ 1`, every forward scheme has density at least
`(3/2 + max(0, ⌊(k - w)/w⌋) + 1/(2w)) / (w + k)`. The proof looks at the windows `W₀` and `W₁`
starting at positions `0` and `w + k` of a uniformly random string of `2(w + k) - 1` characters.
They share no character, so their selected offsets `X₁ = f W₀` and `X₂ = f W₁` are independent and
identically distributed. Along a forward scheme the selected positions never decrease and grow
by at most `w` at each charged context, so the `w + k` contexts between the two windows hold at
least `1 + max(0, ⌊(k - w)/w⌋)` charged contexts, and one more when `X₁ ≤ X₂`; that event has
probability at least `1/2 + 1/(2w)` by `ProbabilityTheory.half_add_le_sum_mul_of_le`.

## Main definitions

* `forwardDensityBound`: the bound `(3/2 + max(0, ⌊(k - w)/w⌋) + 1/(2w)) / (w + k)`.
* `minimizerScheme`: the minimizers scheme, which selects the leftmost smallest `k`-mer of a
  window.

## Main results

* `forwardDensityBound_le_uniformProb_charged`: for a finite nonempty alphabet, `k ≥ 1` and a
  forward scheme `f`, the probability that a uniformly random context of `w + k` characters is
  charged is at least `forwardDensityBound w k`.
* `forwardDensityBound_le_of_hasDensity` (Theorem 3 of the source): for a finite nonempty alphabet
  and `k ≥ 1`, every density `d` of a forward scheme satisfies `forwardDensityBound w k ≤ d`.
* `eventually_three_halves_sub_le_densityFactor`: for a finite nonempty alphabet, a fixed `k ≥ 1`
  and `ε > 0`, for all large enough `w` every forward scheme with density `d` has density factor
  `d (w + 1) ≥ 3/2 - ε`.
* `isForward_minimizerScheme`: for `w ≥ 1`, every minimizers scheme is a forward scheme.

## References

* G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
  *Bioinformatics* 34(13) (2018) i13–i22, Section 2.1.2 (local, forward and minimizers schemes),
  Section 2.1.3 (density and density factor), Section 2.2.3 (Theorem 3) and Section 3.3
  (Lemma 2 and the proof of Theorem 3).
  https://doi.org/10.1093/bioinformatics/bty258
-/

namespace Domains.Biology.ComputationalBiology.ForwardSchemeDensity

open Finset Filter
open scoped BigOperators
open Domains.Biology.ComputationalBiology.ModMinimizer

variable {α : Type*}

@[expose] public section

/-- **Value of the forward-scheme density bound.** For `w k : ℕ`, this is the real number

`(3/2 + max(0, ⌊(k - w)/w⌋) + 1/(2w)) / (w + k)`,

where `⌊(k - w)/w⌋` is the floor of the real quotient. At `w = 0`, Lean's convention `x / 0 = 0`
makes `(k - w)/w` and `1/(2w)` equal to `0`.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Section 2.2.3, Theorem 3.
https://doi.org/10.1093/bioinformatics/bty258 -/
noncomputable def forwardDensityBound (w k : ℕ) : ℝ :=
  (3 / 2 + ((max 0 ⌊((k : ℝ) - w) / w⌋ : ℤ) : ℝ) + 1 / (2 * w)) / (w + k)

/-- **Minimizers scheme.** For `w ≥ 1` and an order `ord : (Fin k → α) → ℝ` on `k`-mers,
with `x` ranked first when `ord x ≤ ord y`, the minimizers scheme selects in a window `W` of
`w + k - 1` characters the start `minimizerPos ord W ∈ {0, …, w - 1}` of its leftmost smallest
`k`-mer.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Section 2.1.2 (minimizers scheme).
https://doi.org/10.1093/bioinformatics/bty258 -/
noncomputable def minimizerScheme {w k : ℕ} (hw : 0 < w) (ord : (Fin k → α) → ℝ) :
    (Fin (w + k - 1) → α) → Fin w :=
  fun W => ⟨minimizerPos ord W, by
    obtain ⟨h, -⟩ := minimizerPos_spec ord W (by omega)
    omega⟩

end

/-! ### Uniform averages over strings -/

private theorem uniformProb_eq_expect' [Fintype α] (n : ℕ) (P : (Fin n → α) → Prop)
    [DecidablePred P] : uniformProb n P = 𝔼 c : Fin n → α, (if P c then (1 : ℝ) else 0) := by
  rw [uniformProb, Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.sum_boole,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin]
  norm_cast

private theorem expect_comp_embedding [Fintype α] [Nonempty α] {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ↪ κ) (g : (ι → α) → ℝ) :
    𝔼 s : κ → α, g (s ∘ e) = 𝔼 c : ι → α, g c := by
  classical
  let E₁ := Equiv.piEquivPiSubtypeProd (fun x : κ => x ∈ Set.range e) (fun _ => α)
  let E₂ : (Set.range e → α) ≃ (ι → α) :=
    Equiv.arrowCongr (Equiv.ofInjective e e.injective).symm (Equiv.refl α)
  have hE : ∀ s : κ → α, s ∘ e = E₂ (E₁ s).1 := by
    intro s
    funext i
    simp [E₁, E₂, Equiv.piEquivPiSubtypeProd, Equiv.arrowCongr]
  calc 𝔼 s : κ → α, g (s ∘ e)
      = 𝔼 q : (Set.range e → α) × ({x // x ∉ Set.range e} → α), g (E₂ q.1) :=
        Fintype.expect_equiv E₁ _ _ fun s => by rw [hE]
    _ = 𝔼 u : Set.range e → α, 𝔼 _v : {x // x ∉ Set.range e} → α, g (E₂ u) := by
        rw [← Finset.expect_product', Finset.univ_product_univ]
    _ = 𝔼 u : Set.range e → α, g (E₂ u) := by
        simp only [Finset.expect_const Finset.univ_nonempty]
    _ = 𝔼 c : ι → α, g c := Fintype.expect_equiv E₂ _ _ fun _ => rfl

/-- For a map `g` from a finite nonempty type to `Fin w`, two independent uniform draws `x`, `y`
satisfy `g x ≤ g y` with probability at least `1/2 + 1/(2w)`. -/
private theorem half_add_le_expect_expect_le {β : Type*} [Fintype β] [Nonempty β] {w : ℕ}
    (g : β → Fin w) :
    1 / 2 + 1 / (2 * w) ≤ 𝔼 x, 𝔼 y, (if g x ≤ g y then (1 : ℝ) else 0) := by
  classical
  set p : Fin w → ℝ := fun i => 𝔼 x, (if g x = i then (1 : ℝ) else 0) with hpdef
  have hp : ∑ i, p i = 1 := by
    simp only [hpdef, ← Finset.expect_sum_comm, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.expect_const Finset.univ_nonempty]
  have hpt : ∀ x y : β, (if g x ≤ g y then (1 : ℝ) else 0) =
      ∑ i, ∑ j with j ≤ i, (if g y = i then (1 : ℝ) else 0) * (if g x = j then 1 else 0) := by
    intro x y
    rw [Finset.sum_eq_single (g y) (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
    simp [Finset.sum_ite_eq, Finset.mem_filter]
  have key : ∑ i, ∑ j with j ≤ i, p i * p j =
      𝔼 x, 𝔼 y, (if g x ≤ g y then (1 : ℝ) else 0) := by
    simp only [hpt, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hpdef, Finset.expect_mul, Finset.expect_comm]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [Finset.mul_expect]
  rw [← key]
  exact ProbabilityTheory.half_add_le_sum_mul_of_le p hp

/-! ### Windows of a string of `2 (w + k) - 1` characters -/

/-- The embedding of the context starting at `i` into a string of `(w + k) + (w + k - 1)`
characters. -/
private def ctxEmb' {w k : ℕ} (i : Fin (w + k)) : Fin (w + k) ↪ Fin ((w + k) + (w + k - 1)) :=
  ⟨fun j => ⟨i + j, by have := i.2; have := j.2; omega⟩, fun a b h => by
    simp only [Fin.mk.injEq] at h
    exact Fin.ext (by omega)⟩

/-- The embedding of the windows starting at `0` and at `w + k` into a string of
`(w + k) + (w + k - 1)` characters. -/
private def pairEmb (w k : ℕ) :
    Fin (w + k - 1) ⊕ Fin (w + k - 1) ↪ Fin ((w + k) + (w + k - 1)) :=
  ⟨Sum.elim (fun j => ⟨j, by have := j.2; omega⟩) (fun j => ⟨w + k + j, by have := j.2; omega⟩),
    by
      intro a b h
      rcases a with a | a <;> rcases b with b | b <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h
      · exact congrArg Sum.inl (Fin.ext h)
      · have := a.2
        omega
      · have := b.2
        omega
      · exact congrArg Sum.inr (Fin.ext (by omega))⟩

private theorem window_eq_firstWindow' {w k : ℕ} (s : Fin ((w + k) + (w + k - 1)) → α)
    (i : Fin (w + k)) : window (w := w) (k := k) s i i.2.le = firstWindow (s ∘ ctxEmb' i) :=
  rfl

private theorem window_succ_eq_secondWindow' {w k : ℕ} (s : Fin ((w + k) + (w + k - 1)) → α)
    (i : Fin (w + k)) :
    window (w := w) (k := k) s (i + 1) i.2 = secondWindow (s ∘ ctxEmb' i) := by
  funext j
  change s ⟨i + 1 + j, _⟩ = s ⟨i + (j + 1 : ℕ), _⟩
  congr 1
  ext
  simp only
  omega

private theorem window_zero_eq {w k : ℕ} (s : Fin ((w + k) + (w + k - 1)) → α) :
    window (w := w) (k := k) s 0 (Nat.zero_le _) = (s ∘ pairEmb w k) ∘ Sum.inl := by
  funext j
  change s ⟨0 + j, _⟩ = s ⟨j, _⟩
  congr 1
  ext
  simp

private theorem window_last_eq {w k : ℕ} (s : Fin ((w + k) + (w + k - 1)) → α) :
    window (w := w) (k := k) s (w + k) le_rfl = (s ∘ pairEmb w k) ∘ Sum.inr :=
  rfl

private theorem selPos_eq' {w k m : ℕ} (f : (Fin (w + k - 1) → α) → Fin w)
    (s : Fin (m + (w + k - 1)) → α) (i : ℕ) (h : i ≤ m) :
    selPos f s i = i + f (window s i h) := by
  simp [selPos, h]

/-! ### Counting charged contexts on one string -/

/-- Along a forward scheme the selected positions of the windows `0, …, w + k` of a string of
`(w + k) + (w + k - 1)` characters never decrease and grow by at most `w` at each charged
context, so `w` times the number of charged contexts is at least the total growth. -/
private theorem growth_le_mul_card {w k : ℕ} {f : (Fin (w + k - 1) → α) → Fin w}
    (hf : IsForward f) (s : Fin ((w + k) + (w + k - 1)) → α) [DecidablePred (Charged f)] :
    ((w : ℤ) + k + (f (window (w := w) (k := k) s (w + k) le_rfl) : ℕ) -
        (f (window (w := w) (k := k) s 0 (Nat.zero_le _)) : ℕ)) ≤
      w * ((univ.filter fun i : Fin (w + k) => Charged f (s ∘ ctxEmb' i)).card : ℤ) := by
  set a : ℕ → ℕ := selPos f s with ha
  have hstep : ∀ i : Fin (w + k), (a i ≠ a (i + 1) ↔ Charged f (s ∘ ctxEmb' i)) := by
    intro i
    rw [ha, selPos_eq' f s i i.2.le, selPos_eq' f s (i + 1) i.2, window_eq_firstWindow',
      window_succ_eq_secondWindow', Charged]
    omega
  have hmono : ∀ i : Fin (w + k), a i ≤ a (i + 1) := by
    intro i
    have := hf (s ∘ ctxEmb' i)
    rw [ha, selPos_eq' f s i i.2.le, selPos_eq' f s (i + 1) i.2, window_eq_firstWindow',
      window_succ_eq_secondWindow']
    omega
  have hjump : ∀ i : Fin (w + k), a (i + 1) ≤ a i + w := by
    intro i
    have := (f (window (w := w) (k := k) s (i + 1) i.2)).2
    rw [ha, selPos_eq' f s i i.2.le, selPos_eq' f s (i + 1) i.2]
    omega
  have htel : ((a (w + k) : ℤ) - a 0) = ∑ i : Fin (w + k), ((a (i + 1) : ℤ) - a i) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ((a (i + 1) : ℤ) - a i))]
    exact (Finset.sum_range_sub (fun i => (a i : ℤ)) (w + k)).symm
  have hle : ∑ i : Fin (w + k), ((a (i + 1) : ℤ) - a i) ≤
      ∑ i : Fin (w + k), (if Charged f (s ∘ ctxEmb' i) then (w : ℤ) else 0) := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hc
    · have := hjump i
      omega
    · have := not_not.mp (mt (hstep i).mp hc)
      omega
  have hsum : ∑ i : Fin (w + k), (if Charged f (s ∘ ctxEmb' i) then (w : ℤ) else 0) =
      w * ((univ.filter fun i : Fin (w + k) => Charged f (s ∘ ctxEmb' i)).card : ℤ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
      mul_comm]
  have h0 : a 0 = f (window (w := w) (k := k) s 0 (Nat.zero_le _)) := by
    rw [ha, selPos_eq' f s 0 (Nat.zero_le _), zero_add]
  have hm : a (w + k) = (w + k) + f (window (w := w) (k := k) s (w + k) le_rfl) := by
    rw [ha, selPos_eq' f s (w + k) le_rfl]
  rw [h0, hm] at htel
  push_cast at htel
  linarith

/-- The integer part of the counting argument: from `w + k + X₂ - X₁ ≤ w J` with
`X₁ < w`, `0 ≤ X₂`, `w, k ≥ 1` and the floor term `a`, the count `J` is at least
`1 + a`, and at least `2 + a` when `X₁ ≤ X₂`. -/
private theorem count_ge {w k J X₁ X₂ a : ℤ} (hw : 1 ≤ w) (hk : 1 ≤ k)
    (h1' : X₁ < w) (h2 : 0 ≤ X₂) (hJ : w + k + X₂ - X₁ ≤ w * J) (ha0 : 0 ≤ a)
    (ha : a = 0 ∨ w * a ≤ k - w) :
    1 + a + (if X₁ ≤ X₂ then 1 else 0) ≤ J := by
  split_ifs with hX
  · by_contra hc
    have hc' : J ≤ 1 + a := by omega
    have := mul_le_mul_of_nonneg_left hc' (by omega : (0 : ℤ) ≤ w)
    rcases ha with rfl | ha
    · nlinarith
    · nlinarith
  · by_contra hc
    have hc' : J ≤ a := by omega
    have := mul_le_mul_of_nonneg_left hc' (by omega : (0 : ℤ) ≤ w)
    rcases ha with rfl | ha
    · nlinarith
    · nlinarith

private theorem floor_term_spec {w : ℕ} (k : ℕ) (hw : 0 < w) :
    0 ≤ max 0 ⌊((k : ℝ) - w) / w⌋ ∧
      (max 0 ⌊((k : ℝ) - w) / w⌋ = 0 ∨ (w : ℤ) * max 0 ⌊((k : ℝ) - w) / w⌋ ≤ k - w) := by
  refine ⟨le_max_left _ _, ?_⟩
  rcases le_or_gt ⌊((k : ℝ) - w) / w⌋ 0 with h | h
  · exact Or.inl (max_eq_left h)
  · right
    rw [max_eq_right h.le]
    have hfl := Int.floor_le (((k : ℝ) - w) / w)
    have hwR : (0 : ℝ) < w := by exact_mod_cast hw
    rw [le_div_iff₀ hwR] at hfl
    have : ((w : ℤ) * ⌊((k : ℝ) - w) / w⌋ : ℝ) ≤ ((k : ℤ) - w : ℤ) := by
      push_cast
      linarith
    exact_mod_cast this

/-! ### The lower bound -/

/-- **Charged-context probability of a forward scheme is at least the bound.** Let `α` be a
finite nonempty alphabet, `w k : ℕ` with `k ≥ 1`, and `f` a forward sampling scheme mapping
windows of `w + k - 1` characters to `{0, …, w - 1}`. Then the probability that the two windows
of a uniformly random context of `w + k` characters select different `k`-mers satisfies

`(3/2 + max(0, ⌊(k - w)/w⌋) + 1/(2w)) / (w + k) ≤ uniformProb (w + k) (Charged f)`.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Section 3.3, proof of Theorem 3 (charged windows between
two disjoint windows).
https://doi.org/10.1093/bioinformatics/bty258 -/
public theorem forwardDensityBound_le_uniformProb_charged [Fintype α] [Nonempty α] {w k : ℕ}
    (hk : 1 ≤ k) {f : (Fin (w + k - 1) → α) → Fin w} (hf : IsForward f) :
    forwardDensityBound w k ≤ uniformProb (w + k) (Charged f) := by
  classical
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h
      exact absurd (f (Classical.arbitrary _)).2 (Nat.not_lt_zero _)
    · exact h
  obtain ⟨hA0, hA1⟩ := floor_term_spec k hw
  set A : ℤ := max 0 ⌊((k : ℝ) - w) / w⌋ with hA
  set N : ℕ := (w + k) + (w + k - 1) with hN
  set J : (Fin N → α) → ℝ := fun s =>
    ∑ i : Fin (w + k), (if Charged f (s ∘ ctxEmb' i) then (1 : ℝ) else 0) with hJdef
  have hJ : ∀ s : Fin N → α, 1 + (A : ℝ) +
      (if f ((s ∘ pairEmb w k) ∘ Sum.inl) ≤ f ((s ∘ pairEmb w k) ∘ Sum.inr) then 1 else 0) ≤
      J s := by
    intro s
    have hg := growth_le_mul_card hf s
    rw [window_zero_eq, window_last_eq] at hg
    have hc := count_ge (w := w) (k := k) (by omega) (by omega)
      (by exact_mod_cast (f ((s ∘ pairEmb w k) ∘ Sum.inl)).2) (Int.natCast_nonneg _) hg hA0 hA1
    have hJs : J s = ((univ.filter fun i : Fin (w + k) => Charged f (s ∘ ctxEmb' i)).card : ℝ) := by
      simp only [hJdef, Finset.sum_boole]
    rw [hJs]
    have hcR : ((1 + A + (if ((f ((s ∘ pairEmb w k) ∘ Sum.inl) : ℕ) : ℤ) ≤
        ((f ((s ∘ pairEmb w k) ∘ Sum.inr) : ℕ) : ℤ) then 1 else 0) : ℤ) : ℝ) ≤
        (((univ.filter fun i : Fin (w + k) => Charged f (s ∘ ctxEmb' i)).card : ℤ) : ℝ) := by
      exact_mod_cast hc
    have hiff : (f ((s ∘ pairEmb w k) ∘ Sum.inl) ≤ f ((s ∘ pairEmb w k) ∘ Sum.inr)) ↔
        (((f ((s ∘ pairEmb w k) ∘ Sum.inl) : ℕ) : ℤ) ≤
          ((f ((s ∘ pairEmb w k) ∘ Sum.inr) : ℕ) : ℤ)) := by
      rw [Fin.le_iff_val_le_val]
      exact_mod_cast Iff.rfl
    rw [if_congr hiff rfl rfl]
    push_cast at hcR
    split_ifs at hcR ⊢ <;> linarith
  have hmean : 1 / 2 + 1 / (2 * w) ≤ 𝔼 s : Fin N → α,
      (if f ((s ∘ pairEmb w k) ∘ Sum.inl) ≤ f ((s ∘ pairEmb w k) ∘ Sum.inr) then (1 : ℝ)
        else 0) := by
    rw [expect_comp_embedding (pairEmb w k)
      (fun c => if f (c ∘ Sum.inl) ≤ f (c ∘ Sum.inr) then (1 : ℝ) else 0)]
    rw [Fintype.expect_equiv (Equiv.sumArrowEquivProdArrow _ _ α)
      (fun c => if f (c ∘ Sum.inl) ≤ f (c ∘ Sum.inr) then (1 : ℝ) else 0)
      (fun q => if f q.1 ≤ f q.2 then (1 : ℝ) else 0) (fun _ => rfl)]
    rw [← Finset.univ_product_univ, Finset.expect_product' (f := fun x y =>
      if f x ≤ f y then (1 : ℝ) else 0)]
    exact half_add_le_expect_expect_le f
  have hsum : ((w : ℝ) + k) * uniformProb (w + k) (Charged f) = 𝔼 s : Fin N → α, J s := by
    rw [uniformProb_eq_expect']
    simp only [hJdef, Finset.expect_sum_comm]
    rw [Finset.sum_congr rfl fun i _ => expect_comp_embedding (ctxEmb' i)
      (fun c => if Charged f c then (1 : ℝ) else 0)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hge := Finset.expect_le_expect (s := (univ : Finset (Fin N → α))) fun s _ => hJ s
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty] at hge
  have hpos : (0 : ℝ) < w + k := by positivity
  rw [forwardDensityBound, div_le_iff₀ hpos]
  rw [← hA]
  linarith

/-- **Lower bound on the density of forward schemes.** Let `α` be a finite
nonempty alphabet, `w k : ℕ` with `k ≥ 1`, and `f` a forward sampling scheme mapping windows of
`w + k - 1` characters to `{0, …, w - 1}`. If `f` has density `d`, then

`(3/2 + max(0, ⌊(k - w)/w⌋) + 1/(2w)) / (w + k) ≤ d`.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Section 2.2.3 and Section 3.3, Theorem 3.
https://doi.org/10.1093/bioinformatics/bty258 -/
public theorem forwardDensityBound_le_of_hasDensity [Fintype α] [Nonempty α] {w k : ℕ}
    (hk : 1 ≤ k) {f : (Fin (w + k - 1) → α) → Fin w} (hf : IsForward f) {d : ℝ}
    (hd : HasDensity f d) : forwardDensityBound w k ≤ d := by
  have hu : d = uniformProb (w + k) (Charged f) := tendsto_nhds_unique hd hf.hasDensity
  rw [hu]
  exact forwardDensityBound_le_uniformProb_charged hk hf

/-- **Density factor of forward schemes for large windows.** Let `α` be a finite nonempty
alphabet, `k ≥ 1` a fixed `k`-mer length and `ε > 0`. For every large enough window size `w`,
every forward sampling scheme `f` mapping windows of `w + k - 1` characters to `{0, …, w - 1}`
and every density `d` of `f`, the density factor satisfies `3/2 - ε ≤ d (w + 1)`.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Section 2.1.3 (density factor), Section 2.2.3 (remark
after Theorem 3) and Section 3.3 (the lower bound on the density factor goes to `1.5` as
`w → ∞`).
https://doi.org/10.1093/bioinformatics/bty258 -/
public theorem eventually_three_halves_sub_le_densityFactor [Fintype α] [Nonempty α] {k : ℕ}
    (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in atTop, ∀ f : (Fin (w + k - 1) → α) → Fin w, IsForward f →
      ∀ d : ℝ, HasDensity f d → 3 / 2 - ε ≤ d * (w + 1) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (3 / 2 * ((k : ℝ) - 1) / ε)
  refine Filter.eventually_atTop.2 ⟨max k M, fun w hw f hf d hd => ?_⟩
  have hkw : k ≤ w := le_of_max_le_left hw
  have hMw : M ≤ w := le_of_max_le_right hw
  have hwR : (0 : ℝ) < w := by
    have : 0 < w := by omega
    exact_mod_cast this
  have hb := forwardDensityBound_le_of_hasDensity hk hf hd
  have hfl : max 0 ⌊((k : ℝ) - w) / w⌋ = 0 := by
    apply max_eq_left
    apply Int.floor_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ hwR.le
    have : (k : ℝ) ≤ w := by exact_mod_cast hkw
    linarith
  rw [forwardDensityBound, hfl, Int.cast_zero, add_zero] at hb
  have hεw : 3 / 2 * ((k : ℝ) - 1) < w * ε := by
    have := lt_of_lt_of_le hM (by exact_mod_cast hMw : (M : ℝ) ≤ w)
    rwa [div_lt_iff₀ hε] at this
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0 : ℝ) < w + k := by positivity
  have h1 : 3 / 2 - ε ≤ (3 / 2 + 1 / (2 * w)) / (w + k) * (w + 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    have e : (3 / 2 + 1 / (2 * (w : ℝ))) * (w + 1) =
        3 / 2 * (w + 1) + 1 / (2 * w) * (w + 1) := by ring
    have ht : 0 ≤ 1 / (2 * (w : ℝ)) * (w + 1) := by positivity
    have hεk : 0 ≤ ε * k := by positivity
    rw [e]
    nlinarith
  have h2 : (3 / 2 + 1 / (2 * w)) / (w + k) * (w + 1) ≤ d * (w + 1) :=
    mul_le_mul_of_nonneg_right hb (by positivity)
  linarith

/-! ### Minimizers schemes -/

/-- **The minimizers scheme is the mod-minimizer with `t = k`.** For `w ≥ 1` and an order
`ord` on `k`-mers, `minimizerScheme hw ord` equals the mod-minimizer `modMinimizer hw ord` with
`t = k`, whose reduction modulo `w` leaves the start `minimizerPos ord W < w` unchanged.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Section 2.1.2 (minimizers scheme).
https://doi.org/10.1093/bioinformatics/bty258 -/
public theorem minimizerScheme_eq_modMinimizer {w k : ℕ} (hw : 0 < w) (ord : (Fin k → α) → ℝ) :
    minimizerScheme hw ord = modMinimizer (k := k) hw ord := by
  funext W
  apply Fin.ext
  exact (Nat.mod_eq_of_lt (minimizerScheme hw ord W).2).symm

/-- **Every minimizers scheme is a forward scheme.** For `w ≥ 1` and every order `ord` on
`k`-mers, the minimizers scheme `minimizerScheme hw ord` is a forward scheme.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Section 2.1.2 ("All minimizers schemes are forward
schemes").
https://doi.org/10.1093/bioinformatics/bty258 -/
public theorem isForward_minimizerScheme {w k : ℕ} (hw : 0 < w) (ord : (Fin k → α) → ℝ) :
    IsForward (minimizerScheme hw ord) := by
  rw [minimizerScheme_eq_modMinimizer]
  exact isForward_modMinimizer hw le_rfl rfl ord

end Domains.Biology.ComputationalBiology.ForwardSchemeDensity
