/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.AcyclicSchema
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# Complete semijoin sweeps on a finite instance

One sweep executes all ordered semijoins, updating extents in place. A sweep can stop
changing rows on a cyclic schema even when the full join is empty. The fixed point here
is for pairwise consistency, not global consistency.
-/

public section

namespace Cslib.Databases.AcyclicSchema

section Commands

variable {N A : Type*} [DecidableEq N] [DecidableEq A] [Fintype A]
variable {sch : N → Finset A} {I : N → Finset (Tuple A ℕ)}

/-- **Semijoin programs preserve schemes.**
Every output row remains defined exactly on the scheme of its own relation when this holds
for the input.

Source: Arenas et al., [Chapter 19, Semijoins and Acyclic CQs, p. 159](https://raw.githubusercontent.com/pdm-book/community/main/pdm-public.pdf#page=167),
for projecting a join back to the left scheme. -/
theorem conforms_runSemijoins (hI : Expr.Conforms sch I) (P : List (N × N)) :
    Expr.Conforms sch (runSemijoins sch P I) := by
  induction P generalizing I with
  | nil => exact hI
  | cons ij P ih => exact ih (conforms_semijoinStep hI ij)

/-- **Semijoin programs preserve inclusion.**
Running the same commands on two instances preserves pointwise inclusion of extents,
even if conformance to the schema is not assumed.

Source: Arenas et al., [Chapter 19, Semijoins and Acyclic CQs, p. 159](https://raw.githubusercontent.com/pdm-book/community/main/pdm-public.pdf#page=167),
for the projection-of-join operation. Program monotonicity is proved here. -/
theorem runSemijoins_mono (sch : N → Finset A) (P : List (N × N)) :
    Monotone (runSemijoins sch P) := by
  induction P with
  | nil => exact monotone_id
  | cons ij P ih =>
    intro I J hIJ
    change runSemijoins sch P (semijoinStep sch I ij) ≤ runSemijoins sch P (semijoinStep sch J ij)
    apply ih
    intro k
    by_cases hk : k = ij.1
    · subst k
      simp only [semijoinStep, Function.update_self, project]
      apply Finset.image_subset_image
      intro t ht
      obtain ⟨v, hv, w, hw, hc, he⟩ := mem_join.mp ht
      exact mem_join.mpr ⟨v, hIJ _ hv, w, hIJ _ hw, hc, he⟩
    · simpa only [semijoinStep, Function.update_of_ne hk] using hIJ k

/-- **Semijoin programs are decreasing on conforming inputs.**
Every row remaining in a relation after a finite program belonged to that relation before
execution. A row deleted by a command cannot return in a later command.

Source: Arenas et al., [Chapter 19, Semijoins and Acyclic CQs, p. 159](https://raw.githubusercontent.com/pdm-book/community/main/pdm-public.pdf#page=167),
for the characterization by compatible right rows. -/
theorem runSemijoins_le (hI : Expr.Conforms sch I) (P : List (N × N)) :
    runSemijoins sch P I ≤ I := by
  induction P generalizing I with
  | nil => exact le_rfl
  | cons ij P ih =>
    refine le_trans (ih (conforms_semijoinStep hI ij)) ?_
    intro k
    by_cases hk : k = ij.1
    · subst k
      rw [semijoinStep, Function.update_self]
      intro t ht
      exact ((mem_project_join_iff (hI ij.1)).mp ht).1
    · simp [semijoinStep, hk]

/-- **Fixed points of a complete semijoin sweep.**
A conforming instance is unchanged by a program containing every ordered relation pair
exactly when it is pairwise consistent. Pairs may repeat and the order is arbitrary.

Source: Arenas et al., [Chapter 19, Algorithm 7, p. 164](https://raw.githubusercontent.com/pdm-book/community/main/pdm-public.pdf#page=172),
for the all-pairs stopping condition. The single-sweep characterization is proved here. -/
theorem runSemijoins_eq_iff_pairwiseConsistent (hI : Expr.Conforms sch I) {P : List (N × N)}
    (hP : ∀ i j, (i, j) ∈ P) : runSemijoins sch P I = I ↔ PairwiseConsistent sch I := by
  refine ⟨?_, fun h => runSemijoins_eq_of_pairwise h P⟩
  intro hfix i j
  have fixes_each (Q : List (N × N)) (hQ : runSemijoins sch Q I = I) :
      ∀ p ∈ Q, semijoinStep sch I p = I := by
    induction Q with
    | nil => simp
    | cons p Q ih =>
      change runSemijoins sch Q (semijoinStep sch I p) = I at hQ
      have hle := runSemijoins_le (conforms_semijoinStep hI p) Q
      rw [hQ] at hle
      have hp : semijoinStep sch I p = I := le_antisymm (runSemijoins_le hI [p]) hle
      rw [hp] at hQ
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hp
      · exact ih hQ q hq
  simpa only [semijoinStep, Function.update_self] using
    congrFun (fixes_each P hfix (i, j) (hP i j)) i

end Commands

/-- If each sweep fixes exactly the finished good instances, then as many sweeps as there
are initial rows suffice. The zero-row premise also covers an empty schedule. -/
private theorem finite_row_descent_schedule {N R : Type*} [Fintype N]
    (good done : (N → Finset R) → Prop)
    (hzero : ∀ X, good X → (∑ s, (X s).card) = 0 → done X)
    (ops : List ((N → Finset R) → (N → Finset R)))
    (hops : ∀ f ∈ ops, ∀ X, good X → good (f X) ∧ f X ≤ X ∧ (f X = X ↔ done X))
    (I : N → Finset R) (hI : good I) (hsize : (∑ s, (I s).card) ≤ ops.length) :
    done (ops.foldl (fun X f => f X) I) := by
  classical
  -- Once finished, no lower bound on the remaining number of sweeps is needed.
  have h : done I ∨ (∑ s, (I s).card) ≤ ops.length := Or.inr hsize
  clear hsize
  induction ops generalizing I with
  | nil => exact h.elim id (fun hz => hzero I hI (Nat.eq_zero_of_le_zero hz))
  | cons f fs ih =>
    obtain ⟨hgood, hsub, hfix⟩ := hops f List.mem_cons_self I hI
    apply ih (fun g hg => hops g (List.mem_cons_of_mem _ hg)) (f I) hgood
    by_cases hd : done I
    · exact Or.inl ((hfix.mpr hd).symm ▸ hd)
    · obtain ⟨s, hs⟩ := Function.ne_iff.mp (hfix.not.mpr hd)
      have hdrop : (∑ t, (f I t).card) < ∑ t, (I t).card :=
        Finset.sum_lt_sum (fun t _ => Finset.card_le_card (hsub t))
          ⟨s, Finset.mem_univ _, Finset.card_lt_card (lt_of_le_of_ne (hsub s) hs)⟩
      exact Or.inr (Nat.le_of_lt_succ (hdrop.trans_le (h.resolve_left hd)))

variable {N A : Type*} [Fintype N] [DecidableEq N] [Fintype A] [DecidableEq A]
variable {sch : N → Finset A} {I : N → Finset (Tuple A ℕ)}

/-- **The pairwise reduction of a finite database instance.** Starting from the input, run
one fixed enumeration of every ordered relation pair as many times as there are initial
rows across all extents. For a conforming input, this computes the greatest subinstance
in which every row has a compatible partner in every relation. It need not equal the
projections of the full join.

Source: Arenas et al., [Chapter 19, Algorithm 7, p. 164](https://raw.githubusercontent.com/pdm-book/community/main/pdm-public.pdf#page=172),
for iterative semijoin pruning. The bounded sweep implementation is proved here. -/
noncomputable def pairwiseReduction (sch : N → Finset A) (I : N → Finset (Tuple A ℕ)) :=
  (runSemijoins sch (Finset.univ : Finset (N × N)).toList)^[∑ i, (I i).card] I

omit [DecidableEq N] in
private theorem pairwise_empty_of_zero {J : N → Finset (Tuple A ℕ)}
    (zero : (∑ i, (J i).card) = 0) : PairwiseConsistent sch J := by
  have empty (i : N) : J i = ∅ := by
    have le := Finset.single_le_sum (fun (j : N) (_ : j ∈ Finset.univ) => Nat.zero_le (J j).card)
      (Finset.mem_univ i)
    exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (zero ▸ le))
  intro i j; rw [empty i, empty j]; simp [project, join]

omit [Fintype N] in
private theorem fold_sweeps_eq_run (blocks : List (List (N × N))) (J : N → Finset (Tuple A ℕ)) :
    blocks.foldl (fun X P => runSemijoins sch P X) J = runSemijoins sch blocks.flatten J := by
  induction blocks generalizing J with
  | nil => rfl
  | cons P tail ih =>
    simp only [List.foldl_cons, List.flatten_cons, runSemijoins, List.foldl_append] at *
    exact ih _

omit [Fintype N] in
private theorem run_replicate_sweeps (P : List (N × N)) (k : ℕ) (J : N → Finset (Tuple A ℕ)) :
    runSemijoins sch (List.replicate k P).flatten J = (runSemijoins sch P)^[k] J := by
  induction k generalizing J with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, Function.iterate_succ_apply]
    exact (List.foldl_append ..).trans (ih _)

/-- **Greatest pairwise-consistent subinstance.** For an input satisfying `Expr.Conforms sch I`,
after sufficiently many complete sweeps,
the extents are pairwise consistent, are contained in the original extents, and contain
every pairwise-consistent subinstance of the input. Here each sweep contains every ordered
pair of relation names, in any order, possibly with repetitions. The orders may differ
between sweeps. The total initial number of rows bounds the number of sweeps required.

Source: Arenas et al., [Chapter 19, Algorithm 7, p. 164](https://raw.githubusercontent.com/pdm-book/community/main/pdm-public.pdf#page=172),
for the greatest-fixed-point interpretation of semijoin pruning. The complete-sweep bound
and the formulation for conforming instances over arbitrary finite schemas are proved here. -/
theorem complete_sweeps_isGreatest (hI : Expr.Conforms sch I) (blocks : List (List (N × N)))
    (covers : ∀ P ∈ blocks, ∀ i j, (i, j) ∈ P)
    (enough : (∑ i, (I i).card) ≤ blocks.length) :
    IsGreatest {J | J ≤ I ∧ PairwiseConsistent sch J} (runSemijoins sch blocks.flatten I) := by
  have stable : PairwiseConsistent sch (runSemijoins sch blocks.flatten I) := by
    rw [← fold_sweeps_eq_run]
    let ops := blocks.map (runSemijoins sch)
    have finish := finite_row_descent_schedule (Expr.Conforms sch) (PairwiseConsistent sch)
      (fun _ _ zero => pairwise_empty_of_zero zero) ops (by
        intro f hf X hX
        obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hf
        exact ⟨conforms_runSemijoins hX P, runSemijoins_le hX P,
          runSemijoins_eq_iff_pairwiseConsistent hX (covers P hP)⟩)
      I hI (by simpa [ops] using enough)
    simpa only [ops, List.foldl_map] using finish
  refine ⟨⟨runSemijoins_le hI _, stable⟩, ?_⟩
  rintro J ⟨le, ok⟩
  calc J = runSemijoins sch blocks.flatten J := (runSemijoins_eq_of_pairwise ok _).symm
       _ ≤ runSemijoins sch blocks.flatten I := runSemijoins_mono sch _ le

/-- **A canonical greatest pairwise-consistent reduction.** For an input satisfying
`Expr.Conforms sch I`, the bounded iteration on the canonical ordering of the relation
pairs produces the greatest pairwise-consistent family below the input, ordered by
inclusion independently at each relation.

Source: Arenas et al., [Chapter 19, Algorithm 7, p. 164](https://raw.githubusercontent.com/pdm-book/community/main/pdm-public.pdf#page=172),
for greatest-fixed-point pruning; this is the canonical bounded implementation. -/
theorem pairwiseReduction_isGreatest (hI : Expr.Conforms sch I) :
    IsGreatest {J | J ≤ I ∧ PairwiseConsistent sch J} (pairwiseReduction sch I) := by
  let P := (Finset.univ : Finset (N × N)).toList
  let k := ∑ i, (I i).card
  have h := complete_sweeps_isGreatest hI (List.replicate k P) (by
    intro Q hQ i j
    have eq := List.eq_of_mem_replicate hQ
    subst Q; exact Finset.mem_toList.mpr (Finset.mem_univ _)) (by simp [k])
  rwa [run_replicate_sweeps] at h

/-- **Complete sweep schedules give the same reduction.** For an input satisfying
`Expr.Conforms sch I`, all sequences of complete sweeps of length at least the initial
total row count give the canonical reduction, even when the order of commands or the
number of duplicate commands varies between sweeps.

Source: Arenas et al., [Chapter 19, Algorithm 7, p. 164](https://raw.githubusercontent.com/pdm-book/community/main/pdm-public.pdf#page=172),
for repeatedly removing unsupported rows; schedule independence follows here by greatestness. -/
theorem run_complete_sweeps_eq (hI : Expr.Conforms sch I) (blocks : List (List (N × N)))
    (covers : ∀ P ∈ blocks, ∀ i j, (i, j) ∈ P)
    (enough : (∑ i, (I i).card) ≤ blocks.length) :
    runSemijoins sch blocks.flatten I = pairwiseReduction sch I :=
  (complete_sweeps_isGreatest hI blocks covers enough).unique (pairwiseReduction_isGreatest hI)

/-- **Nonemptiness of a pairwise-consistent subinstance.** For an input satisfying
`Expr.Conforms sch I`, there exists a pairwise-consistent subinstance with a row in
every relation exactly when the canonical reduction has a row in every relation.
This is a local-support test; without extra hypotheses it does not test whether the
full join is nonempty.

Source: Arenas et al., [Chapter 19, Proposition 19.4 and Algorithm 7, pp. 163–164](https://raw.githubusercontent.com/pdm-book/community/main/pdm-public.pdf#page=171),
for testing existence of nonempty pairwise-consistent sets. This equivalence is the
fixed-point part of the test, without an acyclicity hypothesis. -/
theorem exists_nonempty_pairwise_subinstance_iff (hI : Expr.Conforms sch I) :
    (∃ J ≤ I, PairwiseConsistent sch J ∧ ∀ i, (J i).Nonempty) ↔
      ∀ i, (pairwiseReduction sch I i).Nonempty := by
  have best := pairwiseReduction_isGreatest hI
  constructor
  · rintro ⟨J, le, ok, inhabited⟩ i
    exact (inhabited i).mono (best.2 ⟨le, ok⟩ i)
  · exact fun h => ⟨_, best.1.1, best.1.2, h⟩

end Cslib.Databases.AcyclicSchema
