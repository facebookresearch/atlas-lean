/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.OwnerCoordinates

/-!
# Following the actual residual link of one owner down every cut
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Terminal confinement and divisibility in the recorded host.** Start a valid
dyadic run with distinct tags outside $Y$, with each represented link supported on
$Y$ and of size divisible by $r+1$, for $r>0$. At every depth $j\le L$ the actual link
of each represented owner is supported on its assigned block and remains divisible
by $r+1$. This also applies at depth zero and does not require an even owner population.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: vortex residues; following actual link divisibility through
cohorts)][glockKuhnLoOsthus2023]. -/
public theorem actual_owner_residue {I W : Type*} [DecidableEq W] {r u L : ℕ} (hr : 0 < r)
    (P : Finset I) (Y : Finset W) (key : I → ℕ) (num : W → ℕ) (x : I ↪ W)
    (c : CutLedger r (fun b ↦ cutBlock Y num b 0) (cutCohort P key))
    (G : Finset (Finset W)) (out : ∀ i ∈ P, x i ∉ Y)
    (initial : ∀ i ∈ P, vertexLink G (x i) ⊆ Y.powersetCard r ∧ r + 1 ∣ (vertexLink G (x i)).card)
    (valid : c.Valid u L (cutStage L) (fun b ↦ cutBlock Y num b 1)
      (fun b ↦ cutBlock Y num b 1 \ cutBlock Y num b 2) x G) : ∀ j ≤ L, ∀ i ∈ P,
      vertexLink (c.state j) (x i) ⊆ (dyadicBlock Y num j (key i % 2^j)).powersetCard r ∧
        r + 1 ∣ (vertexLink (c.state j) (x i)).card := by
  classical
  let A := cutCohort P key
  let B := cutBlock Y num
  let F (b : ℕ × ℕ) := cohortCones r x (A b) (B b 0)
  let used (j : ℕ) (b : ℕ × ℕ) :=
    cutUsed r (c.chart b) (cohortTag x (A b)) (c.bulk j b) (c.rows j b)
  have sup (b : ℕ × ℕ) : B b 0 ⊆ Y := Finset.filter_subset ..
  intro j; induction j with
  | zero =>
    intro _ i hi
    have root : dyadicBlock Y num 0 (key i % 2^0) = Y := by simp [dyadicBlock,Nat.mod_one]
    rw [valid.2.1,root]; exact initial i hi
  | succ j ih =>
    intro jl i hi
    have step := valid.2.2 j (by omega)
    let b := ownerBatch key j i
    obtain ⟨active,member,unique,blocks⟩ := owner_batch_facts P Y num key (by omega : j < L) hi
    have here : i ∈ A b := member
    let k : ↥(A b) := ⟨i,here⟩
    have prev := ih (by omega) i hi
    have onBlock : vertexLink (c.state j) (x i) ⊆ (B b 0).powersetCard r := by
      simpa only [blocks 0 (by decide),Nat.add_zero,B,b] using prev.1
    have lowLink : vertexLink (F b ∩ c.state j) (x i) = vertexLink (c.state j) (x i) := by
      ext f; constructor
      · intro h; obtain ⟨away,both⟩ := mem_vertexLink.mp h
        exact mem_vertexLink.mpr ⟨away,(Finset.mem_inter.mp both).2⟩
      · intro h; obtain ⟨away,inH⟩ := mem_vertexLink.mp h
        exact mem_vertexLink.mpr ⟨away,Finset.mem_inter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨i,here,Finset.mem_image_of_mem _ (onBlock h)⟩,inH⟩⟩
    have tagLoss : vertexLink ((cutStage L j).biUnion (used j)) (x i) =
        vertexLink (used j b) (x i) := by
      ext f; constructor
      · intro h; obtain ⟨away,hit⟩ := mem_vertexLink.mp h
        obtain ⟨v,hv,z⟩ := Finset.mem_biUnion.mp hit
        have zone : insert (x i) f ∈ F v := (Finset.mem_inter.mp ((step.2 v hv).2.2.2.1 z)).1
        have coord := (mem_owned_link (P := A v) (K := fun _ ↦ (B v 0).powersetCard r) (out i hi)
          (fun _ _ _ hf ↦ (Finset.mem_powersetCard.mp hf).1.trans (sup v))).mp
          (mem_vertexLink.mpr ⟨away,zone⟩)
        have vb : v = b := unique v hv coord.1
        subst v; exact mem_vertexLink.mpr ⟨away,z⟩
      · intro h; obtain ⟨away,z⟩ := mem_vertexLink.mp h
        exact mem_vertexLink.mpr ⟨away,Finset.mem_biUnion.mpr ⟨b,active,z⟩⟩
    have after : vertexLink (c.state (j+1)) (x i) =
        vertexLink ((F b ∩ c.state j) \ used j b) (x i) := by
      rw [step.1,link_subtract,link_subtract,lowLink]; exact congrArg _ tagLoss
    have chartOut (v : ↥(A b)) : cohortTag x (A b) v ∉ Finset.univ.image (c.chart b) := by
      rw [(valid.1 b).1]; exact fun h ↦ out v.val (Finset.mem_filter.mp v.property).1 (sup b h)
    have childEq := (cohort_chart_cones r x (A b) (c.chart b) (c.child b)).trans
      (congrArg _ (valid.1 b).2)
    have localPass := step.2 b active
    rw [← childEq] at localPass
    have read := cut_residual_divisibility hr (c.chart b) (cohortTag x (A b)) (c.child b)
      (B b 1 \ B b 2) (F b ∩ c.state j) (c.bulk j b) (c.rows j b) chartOut localPass k
    change _ ∧ vertexLink ((F b ∩ c.state j) \ used j b) (x i) ⊆ _ ∧ _ at read
    rw [after]; refine ⟨?_,read.2.2 (lowLink.symm ▸ prev.2)⟩
    have target : (c.child b).image (c.chart b) = dyadicBlock Y num (j+1) (key i % 2^(j+1)) :=
      ((valid.1 b).2).trans (blocks 1 (by decide))
    exact target ▸ read.2.1

end MathlibExt.Combinatorics.UniversalCycles
