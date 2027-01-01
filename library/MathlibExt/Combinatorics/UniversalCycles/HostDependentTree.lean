/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.TaggedBisection
public import MathlibExt.Combinatorics.UniversalCycles.AdaptiveTree
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced defect-preserving binary trees for a fixed family of exterior links
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem mono_defect {I V : Type*} [DecidableEq V] {r : ℕ} {B : Finset V} {P : Finset I}
    {bad : Bool → I → Finset (Finset V)} {a b : ℝ} (h : TaggedDefect r B P bad a) (le : a ≤ b) :
    TaggedDefect r B P bad b := ⟨fun z i hi s hs ↦ (h.1 z i hi s hs).trans le,
      fun z f hf ↦ (h.2 z f hf).trans le⟩

/-- **Host-dependent dyadic trees with uniform inherited tagged defect.** Fix $r,c$ and
$\epsilon>0$. For some positive minimum $K$, take any leaf scale $M\ge K$, a shell $Y$
of size at least $M$, at most $c|Y|$ pair indices, and two fixed hole families for each
pair. Suppose the initial tagged defect in both directions is at most $\rho |Y|$, where
$\rho\ge0$. The shell and the pairs have compatible equitable dyadic trees with every
leaf shell size between $M$ and $2M$ and at most $2cM$ pair indices per leaf. At every
node, for its actual vertex and pair populations, the tagged defect is at most
$(2\rho+\epsilon)$ times its vertex count. The constant does not depend on the depth or
on the ambient size. These trees may be selected before the first packing that changes
the host. The assertion is about these fixed holes, not future packing decisions.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: host-dependent vortices; joint tagged binary hierarchy)][glockKuhnLoOsthus2023]. -/
public theorem host_dependent_tagged_tree (r c : ℕ) (ε : ℝ) (he : 0 < ε) : ∃ K : ℕ, 0 < K ∧
    ∀ M ≥ K, ∀ (V I : Type*) [DecidableEq V] [DecidableEq I] (Y : Finset V) (P : Finset I)
      (bad : Bool → I → Finset (Finset V)) (ρ : ℝ), 0 ≤ ρ → M ≤ Y.card → P.card ≤ c * Y.card →
      TaggedDefect r Y P bad (ρ * Y.card) → ∃ (L : ℕ) (num : V → ℕ) (key : I → ℕ),
        2 ^ L * M ≤ Y.card ∧ Y.card < 2 ^ (L + 1) * M ∧
        (∀ j ≤ L, ∀ i < 2 ^ j, let B := dyadicBlock Y num j i
          let A := dyadicBlock P key j i
          Y.card / 2 ^ j ≤ B.card ∧ B.card ≤ (Y.card + 2 ^ j - 1) / 2 ^ j ∧
          P.card / 2 ^ j ≤ A.card ∧ A.card ≤ (P.card + 2 ^ j - 1) / 2 ^ j ∧
          TaggedDefect r B A bad ((2 * ρ + ε) * B.card)) ∧ ∀ i < 2 ^ L,
            M ≤ (dyadicBlock Y num L i).card ∧ (dyadicBlock Y num L i).card ≤ 2 * M ∧
            (dyadicBlock P key L i).card ≤ 2 * c * M := by
  classical
  let c' := 2 * c
  obtain ⟨D, hd, step⟩ := split_tagged_defects r c' ε he
  obtain ⟨N, hn, drift⟩ := summable_bisection_envelope ε he
  refine ⟨max D N, hd.trans_le (le_max_left ..), ?_⟩
  intro M big V I dv di Y P bad ρ nonneg enough ratio base
  have hD := (le_max_left D N).trans big; have hN := (le_max_right D N).trans big
  have pos := hd.trans_le hD
  let L := Nat.log 2 (Y.card / M)
  let n (l : ℕ) := 2 ^ l * M
  let E (k : ℕ) := 2 * ρ * k + 16 * ε * (Real.sqrt (Real.sqrt k)) ^ 3
  have lower (l) : M ≤ n l := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have double (l) : n (l + 1) = 2 * n l := by dsimp [n]; rw [pow_succ]; ring
  let Good (l : ℕ) (B : Finset V) (A : Finset I) := n l ≤ B.card ∧ B.card ≤ 2 * n l ∧
    A.card ≤ c' * n l ∧ TaggedDefect r B A bad (E (n l))
  have halves (l B A) (h : Good (l + 1) B A) : ∃ S ⊆ B, ∃ Q ⊆ A,
      S.card = B.card / 2 ∧ Q.card = A.card / 2 ∧ Good l S Q ∧ Good l (B \ S) (A \ Q) := by
    dsimp only [Good] at h; rw [double] at h
    obtain ⟨S, sb, Q, qp, sizeS, sizeQ, both⟩ := step (n l) (hD.trans (lower l)) V I B A bad (2*ρ)
      h.1 h.2.1 h.2.2.1 h.2.2.2
    exact ⟨S, sb, Q, qp, sizeS, sizeQ, both true, both false⟩
  have one : 1 ≤ Y.card / M := (Nat.le_div_iff_mul_le pos).mpr (by simpa using enough)
  have lo := (Nat.le_div_iff_mul_le pos).mp (Nat.pow_log_le_self 2 (by omega : Y.card / M ≠ 0))
  have hi := (Nat.div_lt_iff_lt_mul pos).mp
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Y.card / M))
  change n L ≤ Y.card at lo; change Y.card < n (L + 1) at hi
  have up := hi.le.trans_eq (double L)
  have root : Good L Y P := by
    refine ⟨lo, up, ratio.trans ((Nat.mul_le_mul_left c up).trans_eq (by dsimp only [c']; ring)),
      mono_defect base ?_⟩
    have upper : (Y.card : ℝ) ≤ 2 * (n L : ℝ) := by exact_mod_cast up
    have extra : 0 ≤ 16 * ε * (Real.sqrt (Real.sqrt (n L))) ^ 3 := by positivity
    dsimp only [E]; nlinarith [mul_le_mul_of_nonneg_left upper nonneg]
  obtain ⟨num, key, each⟩ := tree_of_balanced_splits Good halves L Y P root
  refine ⟨L, num, key, lo, hi, fun j jl i bound ↦ ?_, fun i bound ↦ ?_⟩
  · obtain ⟨g, balance⟩ := each j jl i bound
    obtain ⟨minSize, _, _, safe⟩ := g
    have envelope := (drift _ (hN.trans (lower (L - j))) (2 * ρ)).1
    refine ⟨balance.1, balance.2.1, balance.2.2.1, balance.2.2.2,
      mono_defect safe (envelope.trans ?_)⟩
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast minSize) (by positivity)
  · have g := (each L le_rfl i bound).1
    simpa only [Good, Nat.sub_self, n, pow_zero, Nat.one_mul, c'] using
      (show _ ∧ _ ∧ _ from ⟨g.1, g.2.1, g.2.2.1⟩)

end MathlibExt.Combinatorics.UniversalCycles
