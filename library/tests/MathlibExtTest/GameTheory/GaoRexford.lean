/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.GaoRexford

/-!
# A three-system commercial routing instance

In the triangle, 2 provides transit to 1, 1 to 0, and 2 and 0 are peers. Vertex 1 prefers
its direct customer route to the uphill-then-peer detour. Vertex 2 instead prefers its
two-hop customer route to its direct peer route. The destination is 0.
-/

namespace MathlibExtTest.GameTheory.GaoRexford

open SimpleGraph MathlibExt.GameTheory.StablePaths

private abbrev triangle : SimpleGraph (Fin 3) := ⊤

private def customer (u v : Fin 3) : Prop := u.val = v.val + 1

private def paths (u : Fin 3) : List (triangle.Walk u 0) :=
  let e {a b : Fin 3} (h : a ≠ b) : triangle.Adj a b := h
  let p₁ := (e (by decide : (1 : Fin 3) ≠ 0)).toWalk
  let p₂ := (e (by decide : (2 : Fin 3) ≠ 0)).toWalk
  Fin.cases [.nil] (Fin.cases [p₁, .cons (e (by decide)) p₂]
    (Fin.cases [.cons (e (by decide)) p₁, p₂] (fun i ↦ i.elim0))) u

private def allowed (u : Fin 3) := (paths u).map Walk.support

private def problem : Instance triangle 0 := Instance.ofLists allowed (by decide) (by decide)

private theorem mem_paths {u : Fin 3} (p : {p // p ∈ problem.permitted u}) : p.val ∈ paths u := by
  obtain ⟨q, hq, he⟩ := List.mem_map.mp (show p.val.support ∈ allowed u from p.prop)
  exact Walk.ext_support he ▸ hq

private theorem commercial : GaoRexford problem customer where
  adjacent := by
    intro u v h
    change u ≠ v
    rintro rfl
    exact (Nat.lt_succ_self u.val).ne h
  acyclic u h := by
    have desc {a b : Fin 3} (hab : Relation.TransGen customer a b) : b.val < a.val := by
      induction hab with
      | single h => exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) h.symm
      | tail _ h ih => exact Nat.lt_trans (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) h.symm) ih
    exact (Nat.lt_irrefl _) (desc h)
  valleyFree := by
    have valid : ∀ u, ∀ p ∈ paths u,
        p.darts.Pairwise fun a b ↦ a.snd.val = a.fst.val + 1 ∨ b.fst.val = b.snd.val + 1 := by
      decide
    exact fun {u} p ↦ valid u _ (mem_paths p)
  customerPref := by
    have scores : ∀ u, ∀ p ∈ paths u, ∀ q ∈ paths u, u.val = p.snd.val + 1 →
        u.val ≠ q.snd.val + 1 →
          (if u = 0 then 0 else (allowed u).length - (allowed u).idxOf q.support) <
          (if u = 0 then 0 else (allowed u).length - (allowed u).idxOf p.support) := by decide
    exact fun {u} p q ↦ scores u _ (mem_paths p) _ (mem_paths q)

private abbrev Assignment := (u : Fin 3) → Option {p // p ∈ problem.permitted u}

private def expected : Assignment := fun u ↦
  let nonempty : ∀ v, 0 < (paths v).length := by decide
  let p := (paths u)[0]'(nonempty u)
  some ⟨p, List.mem_map.mpr ⟨p, List.getElem_mem _, rfl⟩⟩

private theorem expected_stable : problem.IsStable expected := by
  apply (Instance.isStable_ofLists_iff (allowed := allowed) expected).2
  have seq : Instance.sequences expected = ![some [0], some [1, 0], some [2, 1, 0]] := by
    funext u
    exact (by decide : ∀ v, Instance.sequences expected v =
      ![some [0], some [1, 0], some [2, 1, 0]] v) u
  rw [seq]
  decide

/-- **Convergence on a commercial routing triangle.** On the complete three-vertex graph there
is an instance with customer links $2\to1$ and $1\to0$ and a peer link between $0$ and $2$.
It has no dispute wheel and exactly one stable assignment, with routes $(0)$, $(1,0)$ and
$(2,1,0)$. Every fair best-response run eventually selects these routes forever. -/
public theorem triangle_stability :
    ∃ I : Instance (⊤ : SimpleGraph (Fin 3)) 0,
      GaoRexford I (fun u v ↦ u.val = v.val + 1) ∧
      (∀ (k : ℕ) [NeZero k], IsEmpty (DisputeWheel I k)) ∧
      ∃ π, (∀ u, (π u).map (fun p ↦ p.val.support) = ![some [0], some [1, 0], some [2, 1, 0]] u) ∧
        I.IsStable π ∧ (∀ π', I.IsStable π' → π' = π) ∧
        ∀ (σ : ℕ → Set (Fin 3)) (run : ℕ → (u : Fin 3) → Option {p // p ∈ I.permitted u}),
          I.IsRun σ run → (∀ u T, ∃ t, T ≤ t ∧ u ∈ σ t) → ∃ T, ∀ t, T ≤ t → run t = π := by
  obtain ⟨noWheel, π, _, unique, converges⟩ := commercial.stability
  obtain rfl := unique expected expected_stable
  exact ⟨problem, commercial, noWheel, expected, by decide, expected_stable, unique, converges⟩

end MathlibExtTest.GameTheory.GaoRexford
