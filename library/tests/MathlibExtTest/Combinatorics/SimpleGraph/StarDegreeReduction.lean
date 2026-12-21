/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.StarDegreeReduction
import Mathlib.Data.Fin.VecNotation
import Mathlib.Combinatorics.SimpleGraph.Star

open SimpleGraph Finset MathlibExt.Probability.LazySwitchChain

-- Start with two disjoint triangles. At vertex 0 the tie-breaking may select 3 and 4
-- instead of its original neighbors 1 and 2. Two switches are necessary and sufficient.
private abbrev triangles := fromRel (fun a b : Fin 6 => (a.val < 3 ↔ b.val < 3))

private noncomputable def start : Realization (fun _ : Fin 6 => 2) :=
  ⟨triangles, fun v => by
    convert (by decide +kernel : ∀ v, triangles.degree v = 2) v using 1
    apply congrArg (fun h => @degree _ triangles v h); exact Subsingleton.elim ..⟩

open Classical in
private lemma start_neighbors : start.val.neighborFinset 0 = {1, 2} := by
  ext v; rw [mem_neighborFinset]; exact (by decide +kernel :
    ∀ v, triangles.Adj 0 v ↔ v ∈ ({1, 2} : Finset (Fin 6))) v

open Classical in
example : let T : Finset (Fin 6) := {3, 4}
    (∃ moves : List (Proposal (Fin 6)), moves.length = 2 ∧
      (moves.foldl (fun Q p => p.step Q) start).val.neighborFinset 0 = T) ∧
    ∀ moves : List (Proposal (Fin 6)),
      (moves.foldl (fun Q p => p.step Q) start).val.neighborFinset 0 = T → 2 ≤ moves.length := by
  let T : Finset (Fin 6) := {3, 4}
  have n (de : DecidableEq (Fin 6)) : letI := de; (T \ start.val.neighborFinset 0).card = 2 := by
    cases Subsingleton.elim de (instDecidableEqFin 6); rw [start_neighbors]; decide +kernel
  obtain ⟨ps, length, last, _⟩ := switches_to_highest_neighbors start 0 ∅ univ T (by decide)
    (by decide) (empty_subset _) (subset_univ _) (by simp) (empty_subset _) (subset_univ _)
  exact ⟨⟨ps, length.trans (n _), last⟩, fun moves goal => (n _).symm.trans_le
    (missing_neighbors_le_switches start 0 T moves goal)⟩

-- Degrees 2,2,1,1 are graphical, but the two leaves cannot be forced to be each other's
-- neighbors. Cutting off that single allowed star would leave degrees 2,2,0,0.
private abbrev path4 := fromRel (fun a b : Fin 4 =>
  (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 3))

private abbrev profile : Fin 4 → ℕ := ![2, 2, 1, 1]

open Classical in
example : Nonempty (Realization profile) ∧
    ¬∃ R : Realization profile, R.val.neighborFinset 2 ⊆ {3} := by
  constructor
  · exact ⟨⟨path4, fun v => by
      convert (by decide +kernel : ∀ v, path4.degree v = profile v) v using 1
      apply congrArg (fun h => @degree _ path4 v h); exact Subsingleton.elim ..⟩⟩
  · rintro ⟨R, star⟩
    have test := prescribed_star_iff_inequalities (d := profile) 2 ∅ {3} {3}
      (by decide) (by decide) (empty_subset _) Subset.rfl (by simp)
    have cut := (test.mp ⟨R, empty_subset _, star⟩).2.2 ({0} : Finset (Fin 4))
    -- On the reduced sequence 2,2,0,0, the singleton {0} asks for 2 ≤ 1.
    let B : Finset (Fin 4) := {1, 2, 3}
    have enum (de : DecidableEq (Fin 4)) : letI := de; univ \ ({0} : Finset (Fin 4)) = B := by
      cases Subsingleton.elim de (instDecidableEqFin 4); decide
    dsimp only at cut; rw [enum _, show B = {1, 2, 3} from rfl] at cut
    rw [sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset _)),
      sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset _))] at cut
    norm_num [profile] at cut

-- Zero degrees need an explicit check before decrementing: natural subtraction truncates.
-- The residual of (1,0) at the proposed neighbor would be graphical, but (1,0) is not.
open Classical in
example : ¬∃ R : Realization (![1, 0] : Fin 2 → ℕ), R.val.neighborFinset 0 ⊆ {1} := by
  have criterion := prescribed_star_reduction (d := (![1, 0] : Fin 2 → ℕ)) 0 ∅ {1} {1}
    (by decide) (by decide) (empty_subset _) Subset.rfl (by simp)
  rintro ⟨R, hi⟩; have impossible := (criterion.mp ⟨R, empty_subset _, hi⟩).1 1 (by simp)
  exact (by decide : ¬0 < (0 : ℕ)) impossible

-- A required low-degree leaf (1) stays, and the globally highest-degree vertex (6) is
-- forbidden. The two optional neighbors 2 and 3 may both be exchanged for 4 and 5.
private abbrev constrained := fromRel (fun a b : Fin 7 =>
  (a = 0 ∧ b ∈ ({1, 2, 3} : Finset _)) ∨ (b = 6 ∧ a ∈ ({2, 3, 4, 5} : Finset _)) ∨
  (a = 4 ∧ (b = 5 ∨ b = 2)) ∨ (a = 5 ∧ b = 3))

private instance : DecidableRel constrained.Adj := fun x y => by
  unfold constrained; rw [fromRel_adj]; infer_instance

private abbrev degrees : Fin 7 → ℕ := ![3, 1, 3, 3, 3, 3, 4]

private noncomputable def seed : Realization degrees :=
  ⟨constrained, fun v => by
    convert (by decide +kernel : ∀ v, constrained.degree v = degrees v) v using 1
    apply congrArg (fun h => @degree _ constrained v h); exact Subsingleton.elim ..⟩

open Classical in
example : ∃ moves : List (Proposal (Fin 7)),
    (moves.foldl (fun Q p => p.step Q) seed).val.neighborFinset 0 = {1, 4, 5} ∧
    ∀ l p r, moves = l ++ p :: r → let Q := l.foldl (fun Q p => p.step Q) seed
      p.Valid Q.val ∧ Q.val.Adj 0 1 ∧ ¬Q.val.Adj 0 6 := by
  let A : Finset (Fin 7) := {1, 2, 3, 4, 5}
  let T : Finset (Fin 7) := {1, 4, 5}
  let F : Finset (Fin 7) := {1}
  have N : seed.val.neighborFinset 0 = {1, 2, 3} := by
    ext v; rw [mem_neighborFinset]; exact (by decide +kernel :
      ∀ v, constrained.Adj 0 v ↔ v ∈ ({1, 2, 3} : Finset _)) v
  obtain ⟨ps, _, last, path⟩ := switches_to_highest_neighbors seed 0 F A T (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by rw [N]; decide) (by rw [N]; decide)
  refine ⟨ps, last, ?_⟩; intro l p r eq; obtain ⟨valid, keep, allow⟩ := path l p r eq
  exact ⟨valid, (mem_neighborFinset ..).mp (keep (by decide : 1 ∈ F)), fun bad =>
    (by decide : 6 ∉ A) (allow ((mem_neighborFinset ..).mpr bad))⟩

-- In K₁,₃ the center has degree three and the leaves have degree one. With A = univ the
-- center belongs to A, but must not compete for one of the three places in its own star.
private abbrev clawDegrees (v : Fin 4) : ℕ := if v = 0 then 3 else 1

private noncomputable def claw : Realization clawDegrees :=
  ⟨starGraph 0, fun v => by
    have hv : (starGraph (0 : Fin 4)).degree v = clawDegrees v := by
      by_cases h : v = 0
      · subst v; rw [degree_starGraph_center]; decide
      · simpa [clawDegrees, h] using degree_starGraph_of_ne_center h
    convert hv using 1; apply congrArg (fun i => @degree _ (starGraph (0 : Fin 4)) v i)
    exact Subsingleton.elim ..⟩

open Classical in
example : ∃ (T : Finset (Fin 4)) (ps : List (Proposal (Fin 4))),
    T = univ.erase 0 ∧ ps.length = 0 ∧
      (ps.foldl (fun Q p => p.step Q) claw).val.neighborFinset 0 = T := by
  obtain ⟨T, tx, size, fixed, allowed, rank⟩ :=
    exists_highest_completion clawDegrees 0 ∅ univ (by simp) (empty_subset _)
      (by simp) (by decide)
  have sub : T ⊆ univ.erase 0 := fun v hv => mem_erase.mpr ⟨fun h => tx (h ▸ hv), mem_univ _⟩
  have eq : T = univ.erase 0 := eq_of_subset_of_card_le sub (by rw [size]; decide)
  obtain ⟨ps, len, last, _⟩ := switches_to_highest_neighbors claw 0 ∅ univ T tx size fixed
    allowed rank (empty_subset _) (subset_univ _)
  have hN : claw.val.neighborFinset 0 = T := by
    rw [eq]; ext v; rw [mem_neighborFinset, mem_erase]
    change (starGraph (0 : Fin 4)).Adj 0 v ↔ _; simp [ne_comm]
  rw [hN] at len
  have zero (de : DecidableEq (Fin 4)) : letI := de; (T \ T).card = 0 := by
    cases Subsingleton.elim de (instDecidableEqFin 4); simp
  exact ⟨T, ps, eq, len.trans (zero _), last⟩
