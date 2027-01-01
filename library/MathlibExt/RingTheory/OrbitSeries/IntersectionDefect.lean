/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OrbitSeries.RowSeparation
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Ring

/-!
# Adding the hyperplane contributions

Intersect the split column spans one at a time. At each step the sum of the two spaces
has negligible codimension because its quotient has two relatively prime annihilators.
Compare the final intersection with the original column span by successive inverse images
under multiplication by powers of hyperplane equations.
-/

@[expose] public noncomputable section

namespace MathlibExt.OrbitSeries

open MvPolynomial

variable {p n : ℕ} [Fact p.Prime] {G : Subgroup (GL (Fin n) (ZMod p))}
local notation "K" => ZMod p
local notation "S" => MvPolynomial (Fin n) (ZMod p)
local notation "H" => homogeneousSubmodule (Fin n) (ZMod p)

/-- The degree pieces of the blockwise column span at `W`. -/
def splitPiece (G : Subgroup (GL (Fin n) (ZMod p))) (W : Plane p n) (m : ℕ) :=
  rowPiece G m ⊓ ((W.splitSpan G).restrictScalars K)

private def parts (s : Finset (Plane p n)) (G : Subgroup (GL (Fin n) (ZMod p))) (m : ℕ) :=
  rowPiece G m ⊓ ((s.inf fun W => W.splitSpan G).restrictScalars K)

private theorem mem_parts {s : Finset (Plane p n)} {m : ℕ} {v : G → S} :
    v ∈ parts s G m ↔ v ∈ rowPiece G m ∧ ∀ W ∈ s, v ∈ W.splitSpan G := by
  exact and_congr_right fun _ => Submodule.mem_finsetInf

private theorem parts_insert [DecidableEq (Plane p n)] (s : Finset (Plane p n)) (W : Plane p n) :
    parts (insert W s) G = splitPiece G W ⊓ parts s G := by
  funext m
  ext v : 1
  rw [mem_parts]
  change _ ↔ (v ∈ rowPiece G m ∧ v ∈ W.splitSpan G) ∧ v ∈ parts s G m
  rw [mem_parts]
  simp only [Finset.forall_mem_insert]
  tauto

private theorem graded_part (U : Submodule S (G → S)) :
    SetLike.GradedSMul H (fun m => rowPiece G m ⊓ U.restrictScalars K) := by
  constructor
  intro i j a v ha hv
  exact ⟨row_smul ha hv.1, U.smul_mem a hv.2⟩

variable [Fintype G]

/-- Each homogeneous row space indexed by a finite matrix subgroup over the prime field is
finite-dimensional, by `finite_shiftedPi`. -/
theorem row_finite (G : Subgroup (GL (Fin n) (ZMod p))) (m : ℕ) :
    FiniteDimensional K (rowPiece G m) := by
  let _ := Fintype.ofFinite G
  exact finite_shiftedPi (0 : G → ℕ) (fun i => poly_finite p n i) m

private def multiplier (G : Subgroup (GL (Fin n) (ZMod p))) [Fintype G]
    (s : Finset (Plane p n)) : S := ∏ W ∈ s, W.equation ^ Fintype.card G

private theorem multiplier_hom (s : Finset (Plane p n)) :
    (multiplier G s).IsHomogeneous (∑ _W ∈ s, Fintype.card G) := by
  apply IsHomogeneous.prod
  intro W _
  simpa only [mul_one, one_mul] using W.homogeneous.pow (Fintype.card G)

private theorem multiplier_ne (s : Finset (Plane p n)) : multiplier G s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun W _ => pow_ne_zero _ W.ne_zero

private theorem multiplier_mem (s : Finset (Plane p n)) {m : ℕ} {v : G → S}
    (h : v ∈ rowPiece G m) : multiplier G s • v ∈ parts s G ((∑ _W ∈ s, Fintype.card G) + m) := by
  classical
  refine mem_parts.mpr ⟨row_smul (multiplier_hom s) h, fun W hw => ?_⟩
  unfold multiplier
  rw [← Finset.prod_erase_mul _ _ hw, mul_smul]
  exact Submodule.smul_mem _ _ (W.power_mem v)

section
omit [Fintype G]

private theorem negligible {k : ℕ} (data : ScalarData H (k + 1))
    {P Q : ℕ → Submodule (ZMod p) (G → MvPolynomial (Fin n) (ZMod p))}
    (hp : P ≤ rowPiece G) (hq : Q ≤ P) (ap : SetLike.GradedSMul H P)
    (aq : SetLike.GradedSMul H Q) {a b : S} {r d : ℕ}
    (ha : a.IsHomogeneous r) (ha' : a ≠ 0) (ka : Sends a r P Q)
    (hb : b.IsHomogeneous d) (hb' : b ≠ 0) (kb : Sends b d P Q) (hr : IsRelPrime a b) :
    PoleJet (hilbert P - hilbert Q) (k + 1) 0 0 := by
  have hf (j : ℕ) : FiniteDimensional K (P j) := by
    have := row_finite G j
    exact Submodule.finiteDimensional_of_le (hp j)
  exact data.negligible ((independent_pi G (poly_independent p n)).mono hp) hf hq ap aq
    ha ha' ka hb hb' kb (fun _ => hr.dvd_of_dvd_mul_left)

private theorem sum_defect {k : ℕ} (data : ScalarData H (k + 1))
    (s : Finset (Plane p n)) (W : Plane p n) (hw : W ∉ s) :
    PoleJet (hilbert (rowPiece G) - hilbert (splitPiece G W ⊔ parts s G)) (k + 1) 0 0 := by
  let _ := Fintype.ofFinite G
  have ha : (W.equation ^ Fintype.card G).IsHomogeneous (Fintype.card G) := by
    simpa only [mul_one, one_mul] using W.homogeneous.pow (Fintype.card G)
  have hW : SetLike.GradedSMul H (splitPiece G W) := graded_part (W.splitSpan G)
  have hs : SetLike.GradedSMul H (parts s G) := graded_part (s.inf fun U => U.splitSpan G)
  refine negligible data le_rfl (sup_le (fun _ => inf_le_left) (fun _ => inf_le_left))
    ⟨fun _ _ _ _ hx hv => row_smul hx hv⟩ ?_ ha (pow_ne_zero _ W.ne_zero) ?_
    (multiplier_hom (G := G) s) (multiplier_ne (G := G) s) ?_ ?_
  · constructor
    intro i j a v ha' hv
    obtain ⟨u, hu, w, hw', rfl⟩ := Submodule.mem_sup.mp hv
    rw [smul_add]
    exact Submodule.add_mem_sup (hW.smul_mem ha' hu) (hs.smul_mem ha' hw')
  · intro m v hv
    exact Submodule.mem_sup_left (show _ ∈ splitPiece G W _ from ⟨row_smul ha hv, W.power_mem v⟩)
  · exact fun _ _ hv => Submodule.mem_sup_right (multiplier_mem s hv)
  · unfold multiplier
    apply IsRelPrime.prod_right
    intro U hu
    have hne : W ≠ U := fun e => hw (e.symm ▸ hu)
    exact (Plane.relPrime hne).pow

private theorem parts_defect {k : ℕ} (data : ScalarData H (k + 1)) {q : Plane p n → ℚ}
    (h : ∀ W, PoleJet (hilbert (rowPiece G) - hilbert (splitPiece G W)) (k + 1) 0 (q W))
    (s : Finset (Plane p n)) :
    PoleJet (hilbert (rowPiece G) - hilbert (parts s G)) (k + 1) 0 (∑ W ∈ s, q W) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : parts ∅ G = rowPiece G := by funext m; ext v : 1; simp [mem_parts]
    rw [he, sub_self, Finset.sum_empty]
    exact PoleJet.zero _
  | @insert W s hw ih =>
    have hf (j : ℕ) : FiniteDimensional K (splitPiece G W j) := by
      have := row_finite G j
      exact Submodule.finiteDimensional_of_le
        (show splitPiece G W j ≤ rowPiece G j from inf_le_left)
    have hg (j : ℕ) : FiniteDimensional K (parts s G j) := by
      have := row_finite G j
      exact Submodule.finiteDimensional_of_le (show parts s G j ≤ rowPiece G j from inf_le_left)
    rw [parts_insert, Finset.sum_insert hw]
    have he := ((h W).add ih).sub (sum_defect (G := G) data s W hw)
    have eq := hilbert_sup_inf hf hg
    rw [show hilbert (splitPiece G W ⊔ parts s G) = _ from eq_sub_of_add_eq eq] at he
    convert he using 1 <;> ring

end

variable [Fintype (Plane p n)]

private def stage (s : Finset (Plane p n)) (G : Subgroup (GL (Fin n) (ZMod p))) [Fintype G]
    (m : ℕ) := parts Finset.univ G m ⊓
      ((columnSpan G).restrictScalars K).comap (Algebra.lsmul K K (G → S) (multiplier G s))

private theorem stage_act (s : Finset (Plane p n)) : SetLike.GradedSMul H (stage s G) := by
  constructor
  intro i j a v ha hv
  have act : SetLike.GradedSMul H (parts Finset.univ G) :=
    graded_part (Finset.univ.inf fun U : Plane p n => U.splitSpan G)
  refine ⟨act.smul_mem ha hv.1, ?_⟩
  change multiplier G s • a • v ∈ columnSpan G
  rw [smul_comm]
  exact Submodule.smul_mem _ _ hv.2

private theorem stage_step [DecidableEq (Plane p n)] {k : ℕ} (data : ScalarData H (k + 1))
    (s : Finset (Plane p n)) (W : Plane p n) (hw : W ∉ s) :
    PoleJet (hilbert (stage (insert W s) G) - hilbert (stage s G)) (k + 1) 0 0 := by
  obtain ⟨a, d, ha, hn, hc⟩ := W.clear_blocks G
  have ha' : a ≠ 0 := fun e => hn (e ▸ dvd_zero _)
  have he : multiplier G (insert W s) = W.equation ^ Fintype.card G * multiplier G s :=
    Finset.prod_insert hw
  have act : SetLike.GradedSMul H (parts Finset.univ G) :=
    graded_part (Finset.univ.inf fun U : Plane p n => U.splitSpan G)
  have hW : (W.equation ^ Fintype.card G).IsHomogeneous (Fintype.card G) := by
    simpa only [mul_one, one_mul] using W.homogeneous.pow (Fintype.card G)
  refine negligible data (fun _ _ hv => hv.1.1) ?_ (stage_act _) (stage_act _) hW
    (pow_ne_zero _ W.ne_zero) ?_ ha ha' ?_
    (W.prime.irreducible.isRelPrime_iff_not_dvd.mpr hn).pow_left
  · intro m v hv
    refine ⟨hv.1, ?_⟩
    change multiplier G (insert W s) • v ∈ columnSpan G
    rw [he, mul_smul]
    exact Submodule.smul_mem _ _ hv.2
  · intro m v hv
    refine ⟨act.smul_mem hW hv.1, ?_⟩
    change multiplier G s • W.equation ^ Fintype.card G • v ∈ columnSpan G
    rw [smul_comm, ← mul_smul, ← he]
    exact hv.2
  · intro m v hv
    refine ⟨act.smul_mem ha hv.1, ?_⟩
    exact (columnSpan G).smul_mem _ (hc v ((mem_parts.mp hv.1).2 W (Finset.mem_univ W)))

private theorem stage_empty : stage ∅ G = columnPiece G := by
  funext m
  ext v : 1
  change (v ∈ parts Finset.univ G m ∧ multiplier G ∅ • v ∈ columnSpan G) ↔
    v ∈ rowPiece G m ∧ v ∈ columnSpan G
  rw [mem_parts, show multiplier G ∅ = 1 from Finset.prod_empty, one_smul]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun W _ => W.le_splitSpan G h.2⟩, h.2⟩⟩

private theorem stage_all : stage Finset.univ G = parts Finset.univ G := by
  exact le_antisymm (fun _ => inf_le_left) fun _ v hv => ⟨hv, Plane.product_mem v⟩

private theorem stage_defect {k : ℕ} (data : ScalarData H (k + 1)) (s : Finset (Plane p n)) :
    PoleJet (hilbert (stage s G) - hilbert (columnPiece G)) (k + 1) 0 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [stage_empty, sub_self]; exact PoleJet.zero _
  | @insert W s hw ih =>
    simpa only [sub_add_sub_cancel, add_zero] using (stage_step (G := G) data s W hw).add ih

omit [Fintype G] in
/-- At a positive exponent giving scalar data for the polynomial ring, if splitting by each
hyperplane gives a row-space quotient with leading term zero and second coefficient `q W`,
the quotient by the full column span has leading term zero and second coefficient the sum
of the `q W`. -/
theorem sum_hyperplanes {k : ℕ} (data : ScalarData H (k + 1)) {q : Plane p n → ℚ}
    (h : ∀ W, PoleJet (hilbert (rowPiece G) - hilbert (splitPiece G W)) (k + 1) 0 (q W)) :
    PoleJet (hilbert (rowPiece G) - hilbert (columnPiece G)) (k + 1) 0 (∑ W, q W) := by
  let _ := Fintype.ofFinite G
  have he := stage_defect (G := G) data Finset.univ
  rw [stage_all] at he
  simpa only [sub_add_sub_cancel, add_zero] using (parts_defect data h Finset.univ).add he

end MathlibExt.OrbitSeries
