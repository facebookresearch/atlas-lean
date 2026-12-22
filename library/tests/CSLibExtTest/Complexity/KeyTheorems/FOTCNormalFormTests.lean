/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.FOTC.Internal.NormalForm

namespace Cslib.Complexity.FOTC.Internal

open MetaMathlibExt.Complexity.KeyTheorems.FOTC

-- `Relation.RelatesWithinSteps` and pigeonhole bound on a 3-vertex directed path `0 → 1 → 2`.
private def pathRel3 (a b : Fin 3) : Prop :=
  (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 2)

example : Relation.RelatesWithinSteps pathRel3 ⟨0, by omega⟩ ⟨2, by omega⟩ 2 :=
  (Relation.RelatesWithinSteps.single (b := (⟨1, by omega⟩ : Fin 3)) (Or.inl ⟨rfl, rfl⟩)).trans
    (Relation.RelatesWithinSteps.single (Or.inr ⟨rfl, rfl⟩))

example : ¬ Relation.RelatesWithinSteps pathRel3 ⟨0, by omega⟩ ⟨2, by omega⟩ 1 := by
  rintro ⟨m, hm, hstep⟩
  cases hstep with
  | tail u _ n hpre hst =>
    have hn : n = 0 := by omega
    subst hn
    have hu : (⟨0, by omega⟩ : Fin 3) = u := Relation.RelatesInSteps.zero hpre
    subst hu
    rcases hst with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h

example : Relation.RelatesWithinSteps pathRel3 ⟨0, by omega⟩ ⟨2, by omega⟩ (Fintype.card (Fin 3)) :=
  relatesWithinSteps_card_of_reflTransGen
    (Relation.ReflTransGen.head (b := (⟨1, by omega⟩ : Fin 3)) (Or.inl ⟨rfl, rfl⟩)
      (Relation.ReflTransGen.single (Or.inr ⟨rfl, rfl⟩)))

-- `(a + 1)`-tuple value threshold `tupleVal v < n ^ a ↔ (v 0).val = 0`.
example : tupleVal (fun i : Fin 3 => if i.val = 0 then (⟨0, by omega⟩ : Fin 2) else ⟨1, by omega⟩) <
    2 ^ 2 :=
  (tupleVal_lt_pow_iff _).mpr rfl

example : ¬ tupleVal (fun i : Fin 3 => if i.val = 0 then (⟨1, by omega⟩ : Fin 2) else ⟨0, by omega⟩) <
    2 ^ 2 := by
  rw [tupleVal_lt_pow_iff]; decide

-- `negStdReachF` on a 3-vertex graph: unreachable (`0 → 1`, no edge to `2`) vs reachable (`0 → 1 → 2`).
private def disconnected3 : TCOrderedGraph :=
  (3, [false, true,  false,
       false, false, false,
       false, false, false])

private def connected3 : TCOrderedGraph :=
  (3, [false, true,  false,
       false, false, true,
       false, false, false])

private theorem no_edge_to_two_disconnected3 (u v : Fin 3)
    (h : tcEdge disconnected3 u v) : v.val ≤ 1 := by
  simp only [tcEdge, disconnected3] at h
  rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
  match u, v with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1 => simp
  | 0, 2 | 1, 2 | 2, 2 => simp at h
  | _ + 3, _ | _, _ + 3 => omega

example : tcEval disconnected3 (fun _ => ⟨0, by decide⟩) (tcBase disconnected3)
    (negStdReachF 1 (edgeF 0 1)) := by
  rw [tcEval_negStdReachF disconnected3 (by decide)]
  intro hr
  have hinv : ∀ v : Fin 1 → Fin 3,
      Relation.ReflTransGen
        (fun s t : Fin 1 → Fin 3 =>
          tcEval disconnected3 (tcBodyEnv s t (fun _ => ⟨0, by decide⟩))
            (tcBase disconnected3) (edgeF 0 1))
        (minTuple 3 1 (by decide)) v → (v 0).val ≤ 1 := by
    intro v h
    induction h with
    | refl => decide
    | tail _ hst _ =>
      rw [tcEval_edgeF] at hst
      exact no_edge_to_two_disconnected3 _ _ hst
  have hle := hinv _ hr
  simp [maxTuple, disconnected3] at hle

example : ¬ tcEval connected3 (fun _ => ⟨0, by decide⟩) (tcBase connected3)
    (negStdReachF 1 (edgeF 0 1)) := by
  rw [tcEval_negStdReachF connected3 (by decide), not_not]
  let mid : Fin 1 → Fin 3 := fun _ => ⟨1, by omega⟩
  refine Relation.ReflTransGen.head (b := mid) ?_ (Relation.ReflTransGen.single ?_)
  · simp [tcEval_edgeF, tcEdge, connected3, tcBodyEnv, minTuple, mid]
  · simp [tcEval_edgeF, tcEdge, connected3, tcBodyEnv, maxTuple, mid]

-- `exists_normal_form` on a negated transitive-closure sentence (reachability from `min` to `max`).
private def reachMinMaxF : TCFO :=
  .exists (.exists (.and (isMinF 0)
    (.and (isMaxF 1) (tcTuples (a := 1) (edgeF 0 1) (fun _ => 0) (fun _ => 1)))))

example : ∃ (a : ℕ) (ψ : TCFO), 0 < a ∧ IsFO ψ ∧
    StdReach disconnected3 (by decide) (fun _ => ⟨0, by decide⟩) a ψ ∧
    ¬ StdReach connected3 (by decide) (fun _ => ⟨0, by decide⟩) a ψ := by
  obtain ⟨a, ψ, ha, hfo, hev⟩ := exists_normal_form (.not reachMinMaxF)
  refine ⟨a, ψ, ha, hfo, ?_, ?_⟩
  · rw [← hev disconnected3 (by decide)]
    simp only [tcSat, tcEval_not, reachMinMaxF, tcEval_exists, tcEval_and, tcEval_isMinF,
      tcEval_isMaxF, tcEval_tcTuples, consEnv_zero, consEnv_succ]
    rintro ⟨v1, v0, hv0, hv1, hr⟩
    have hinv : ∀ s : Fin 1 → Fin 3,
        Relation.ReflTransGen
          (fun x y : Fin 1 → Fin 3 =>
            tcEval disconnected3
              (tcBodyEnv x y (consEnv v0 (consEnv v1 (fun _ => ⟨0, by decide⟩))))
              (tcBase disconnected3) (edgeF 0 1))
          (fun _ => v0) s → (s 0).val ≤ 1 := by
      intro s h
      induction h with
      | refl => simp only; omega
      | tail _ hst _ =>
        rw [tcEval_edgeF] at hst
        exact no_edge_to_two_disconnected3 _ _ hst
    have hle := hinv (fun _ => v1) hr
    have h3 : disconnected3.1 = 3 := rfl
    omega
  · rw [← hev connected3 (by decide)]
    simp only [tcSat, tcEval_not, not_not, reachMinMaxF, tcEval_exists, tcEval_and, tcEval_isMinF,
      tcEval_isMaxF, tcEval_tcTuples, consEnv_zero, consEnv_succ]
    refine ⟨⟨2, by decide⟩, ⟨0, by decide⟩, rfl, rfl, ?_⟩
    let mid : Fin 1 → Fin 3 := fun _ => ⟨1, by omega⟩
    refine Relation.ReflTransGen.head (b := mid) ?_ (Relation.ReflTransGen.single ?_)
    · simp [tcEval_edgeF, tcEdge, connected3, tcBodyEnv, mid]
    · simp [tcEval_edgeF, tcEdge, connected3, tcBodyEnv, mid]

end Cslib.Complexity.FOTC.Internal
