/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.SupportIdealCube.Blocks
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic

/-!
# Finite observation windows for continuous pseudometric observations
-/

public noncomputable section

open Set Function Filter Topology Order
open scoped Topology
namespace Topology.SupportIdealCube

variable {A : Type*}
local notation "B" => A → Bool
local notation "X(" J ")" => {x : B // x ⁻¹' singleton true ∈ J}

variable {J : Order.Ideal (Set A)} {M : Type*} [PseudoMetricSpace M]

private lemma finite_witness (fin : AdmitsFinite J) (f : C(X(J), M)) {ε : ℝ} (pos : 0 < ε)
    (F : Finset A) {x y : X(J)} (same : EqOn x.val y.val F) (gap : ε ≤ dist (f x) (f y)) :
    ∃ T : Finset A, ∃ p q : X(J), p.val ⁻¹' {true} ⊆ T ∧ q.val ⁻¹' {true} ⊆ T ∧ EqOn p.val q.val F ∧
      ε / 2 ≤ dist (f p) (f q) := by
  classical
  let pts (p : X(J)) (T : Finset A) := fill T (fin T T.finite_toSet) p.val
  have L (p : X(J)) : Tendsto (fun T => f (pts p T)) atTop (𝓝 (f p)) :=
    f.continuous.continuousAt.tendsto.comp (tendsto_subtype_rng.mpr (cuts_converge p.val))
  have ev := ((L x).dist (L y)).eventually (lt_mem_nhds (show ε / 2 < dist (f x) (f y) by linarith))
  obtain ⟨T, hT⟩ := ev.exists
  refine ⟨T, pts x T, pts y T, ?_, ?_, ?_, hT.le⟩
  · change cut _ _ ⁻¹' {true} ⊆ _; rw [support_cut]; exact inter_subset_right
  · change cut _ _ ⁻¹' {true} ⊆ _; rw [support_cut]; exact inter_subset_right
  · intro i hi; change cut _ _ _ = cut _ _ _; simp [cut, same hi]

/-- **One finite set of coordinates controls every pair to a prescribed positive tolerance.**
Suppose the support ideal contains every countable subset of the index set. For a continuous
pseudometric-valued observation of its supported Boolean cube, for each positive tolerance
there is one finite set of bits such that agreement there makes the distance between the
observed values strictly smaller than the tolerance, everywhere in the subspace.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20′4, 20.G–H and 20.15, printed p. 109, for context on binary product topologies only.
The ideal-level statement here is derived. -/
theorem finite_control (h : AdmitsCountable J) (f : C(X(J), M)) {ε : ℝ} (pos : 0 < ε) :
    ∃ F : Finset A, ∀ x y : X(J), EqOn x.val y.val F → dist (f x) (f y) < ε := by
  classical
  by_contra! bad
  have pair (F : Finset A) : ∃ T : Finset A, ∃ p q : X(J),
      p.val ⁻¹' {true} ⊆ T ∧ q.val ⁻¹' {true} ⊆ T ∧ EqOn p.val q.val F ∧
        ε / 2 ≤ dist (f p) (f q) := by
    obtain ⟨x, y, e, g⟩ := bad F
    exact finite_witness (fun S hs => h S hs.countable) f pos F e g
  choose T x y hx hy agree gap using pair
  let F : ℕ → Finset A := Nat.rec ∅ fun _ s => s ∪ T s
  have mono : Monotone F := monotone_nat_of_le_succ fun _ => Finset.subset_union_left
  let D : Set A := ⋃ n : ℕ, {i | i ∈ F n}
  have hd : D ∈ J := h D (countable_iUnion fun n => (F n).countable_toSet)
  have sub (n : ℕ) : {i | i ∈ T (F n)} ⊆ D :=
    (show {i | i ∈ T (F n)} ⊆ F (n + 1) from Finset.subset_union_right).trans
      (subset_iUnion (fun k => {i | i ∈ F k}) (n + 1))
  let z (n : ℕ) := (x (F n), y (F n))
  have inB (n : ℕ) : (z n).1.val ⁻¹' {true} ⊆ D ∧ (z n).2.val ⁻¹' {true} ⊆ D :=
    ⟨(hx _).trans (sub n), (hy _).trans (sub n)⟩
  have c := compact_block_in D hd
  obtain ⟨p, hp, cl⟩ := (c.prod c).exists_mapClusterPt_of_frequently (l := atTop) (f := z)
    (Eventually.of_forall inB).frequently
  have eq : p.1 = p.2 := by
    apply Subtype.ext; funext i; by_cases mem : i ∈ D
    · obtain ⟨n, hn⟩ := mem_iUnion.mp mem
      have closed : IsClosed {p : X(J) × X(J) | p.1.val i = p.2.val i} :=
        isClosed_eq ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
          ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
      apply closed.mem_of_mapClusterPt cl
      filter_upwards [eventually_ge_atTop n] with k hk; exact agree _ (mono hk hn)
    · cases a : p.1.val i <;> cases b : p.2.val i <;> first | rfl | exact (mem (hp.1 a)).elim |
        exact (mem (hp.2 b)).elim
  have closed : IsClosed {p : X(J) × X(J) | ε / 2 ≤ dist (f p.1) (f p.2)} :=
    isClosed_le continuous_const
      ((f.continuous.comp continuous_fst).dist (f.continuous.comp continuous_snd))
  have no : ε / 2 ≤ dist (f p.1) (f p.2) :=
    closed.mem_of_mapClusterPt cl (Eventually.of_forall fun n => gap (F n))
  rw [eq, dist_self] at no; linarith

end Topology.SupportIdealCube
