/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.Quasicategory.SpecialOuterHorn

/-!
# Canonical forms of simplices and their status

Let `X` be a simplicial set. A *head action* (`SSet.HeadAction`) is an operation which composes the
first edge of a simplex of positive dimension with an edge ending at its first vertex, and leaves
the face opposite to the first vertex unchanged. A simplex is *strict* (`SSet.HeadAction.Strict`) if
it is obtained by this operation from a degenerate simplex `X.σ 0 s`.

A *system of canonical forms* (`SSet.CanSystem`) for a head action chooses for every simplex `x` of
positive dimension a simplex `can x` with the same face opposite to the first vertex, and an edge
`res x` such that `x` is obtained from `can x` by composition with `res x`.

Given such a system, every simplex has a *status* (`SSet.CanSystem.status`). It distinguishes the
simplices obtained from vertices by strict composition, simplices known to be degenerate, simplices
of type (I) and simplices of type (II). The main results describe the simplex of type (I) attached
to a simplex of type (II) (`SSet.CanSystem.two_spec`), the converse (`SSet.CanSystem.one_spec`), and
the status of the other faces of the simplices of type (I) (`SSet.CanSystem.two_face`,
`SSet.CanSystem.path_face`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

public section

open CategoryTheory Opposite Simplicial

universe u

namespace SSet

variable {X : SSet.{u}}

/- The first vertex of a simplex. -/
@[expose]
def initVertex {n : ℕ} (x : X _⦋n⦌) : X _⦋0⦌ := X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x

/- The edge from the first vertex to the second vertex of a simplex of positive dimension. -/
@[expose]
def initEdge {n : ℕ} (x : X _⦋n + 1⦌) : X _⦋1⦌ := X.map (firstEdge n).op x

lemma initVertex_map {n m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (hf : f.toOrderHom 0 = 0) (x : X _⦋n⦌) :
    initVertex (X.map f.op x) = initVertex x := by
  change X.map _ (X.map _ x) = X.map _ x
  rw [← Functor.map_comp_apply, ← op_comp]
  congr 3
  ext i; fin_cases i; exact congrArg Fin.val hf

@[simp] private lemma initVertex_δ_succ {n : ℕ} (j : Fin (n + 1)) (x : X _⦋n + 1⦌) :
    initVertex (X.δ j.succ x) = initVertex x :=
  initVertex_map _ (by change Fin.succAbove j.succ 0 = 0; simp) x

@[simp] lemma initVertex_σ {n : ℕ} (j : Fin (n + 1)) (x : X _⦋n⦌) :
    initVertex (X.σ j x) = initVertex x :=
  initVertex_map _ (by change Fin.predAbove j 0 = 0; simp) x

lemma initVertex_zero (x : X _⦋0⦌) : initVertex x = x := by
  change X.map _ x = x
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]

lemma initVertex_edge (x : X _⦋1⦌) : initVertex x = X.δ 1 x := by
  rw [← initVertex_zero (X.δ 1 x)]; exact (initVertex_δ_succ 0 x).symm

private lemma initEdge_edge (x : X _⦋1⦌) : initEdge x = x := by
  change X.map _ x = x
  rw [firstEdge_zero, op_id, Functor.map_id_apply]

private lemma initEdge_δ {n : ℕ} (j : Fin (n + 1)) (x : X _⦋n + 2⦌) :
    initEdge (X.δ j.succ.succ x) = initEdge x := by
  change X.map _ (X.map _ x) = X.map _ x
  rw [← Functor.map_comp_apply, ← op_comp, firstEdge_comp_δ _ _ (by simp)]

private lemma initEdge_σ_zero {n : ℕ} (x : X _⦋n⦌) : initEdge (X.σ 0 x) = X.σ 0 (initVertex x) := by
  change X.map _ (X.map _ x) = X.map _ (X.map _ x)
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
  congr 3
  ext i
  fin_cases i <;> rfl

variable (X) in
/- An operation `pre u x`, for an edge `u` and a simplex `x` of positive dimension, with the
following properties when the target of `u` is the first vertex of `x`: the source of `u` is the
first vertex of `pre u x`, the operation is compatible with the faces and degeneracies which do not
involve the first vertex, and it is unital and associative. -/
structure HeadAction where
  /- The simplex obtained from `x` by composition of its first edge with `u`. -/
  pre : ∀ {n : ℕ}, X _⦋1⦌ → X _⦋n + 1⦌ → X _⦋n + 1⦌
  δ_zero_pre : ∀ {n : ℕ} (u : X _⦋1⦌) (x : X _⦋n + 1⦌), X.δ 0 u = initVertex x →
    X.δ 0 (pre u x) = X.δ 0 x
  δ_succ_pre : ∀ {n : ℕ} (u : X _⦋1⦌) (x : X _⦋n + 2⦌) (j : Fin (n + 2)), X.δ 0 u = initVertex x →
    X.δ j.succ (pre u x) = pre u (X.δ j.succ x)
  δ_one_pre : ∀ (u x : X _⦋1⦌), X.δ 0 u = initVertex x → X.δ 1 (pre u x) = X.δ 1 u
  σ_succ_pre : ∀ {n : ℕ} (u : X _⦋1⦌) (x : X _⦋n + 1⦌) (j : Fin (n + 1)), X.δ 0 u = initVertex x →
    X.σ j.succ (pre u x) = pre u (X.σ j.succ x)
  pre_id : ∀ {n : ℕ} (x : X _⦋n + 1⦌), pre (X.σ 0 (initVertex x)) x = x
  pre_pre : ∀ {n : ℕ} (v u : X _⦋1⦌) (x : X _⦋n + 1⦌), X.δ 0 u = initVertex x → X.δ 0 v = X.δ 1 u →
    pre v (pre u x) = pre (pre v u) x
  pre_σ : ∀ u : X _⦋1⦌, pre u (X.σ 0 (X.δ 0 u)) = u

namespace HeadAction
variable (H : HeadAction X)

private lemma initVertex_pre {n : ℕ} (u : X _⦋1⦌) (x : X _⦋n + 1⦌) (h : X.δ 0 u = initVertex x) :
    initVertex (H.pre u x) = X.δ 1 u := by
  induction n with
  | zero => rw [initVertex_edge]; exact H.δ_one_pre u x h
  | succ n ih =>
    rw [← initVertex_δ_succ 0, H.δ_succ_pre u x 0 h]
    exact ih _ (h.trans (initVertex_δ_succ _ _).symm)

private lemma initEdge_pre {n : ℕ} (u : X _⦋1⦌) (x : X _⦋n + 1⦌) (h : X.δ 0 u = initVertex x) :
    initEdge (H.pre u x) = H.pre u (initEdge x) := by
  induction n with
  | zero => rw [initEdge_edge, initEdge_edge]
  | succ n ih =>
    rw [← initEdge_δ 0, H.δ_succ_pre u x (Fin.succ 0) h,
      ih _ (h.trans (initVertex_δ_succ _ _).symm), initEdge_δ]

/- The simplex with first edge `u` and opposite face `s` given by the head action. -/
@[expose]
def cons {n : ℕ} (u : X _⦋1⦌) (s : X _⦋n⦌) : X _⦋n + 1⦌ := H.pre u (X.σ 0 s)

section cons
variable {n : ℕ} (u v : X _⦋1⦌)

lemma δ_zero_cons (s : X _⦋n⦌) (h : X.δ 0 u = initVertex s) : X.δ 0 (H.cons u s) = s :=
  (H.δ_zero_pre _ _ (h.trans (initVertex_σ _ _).symm)).trans
    (δ_comp_σ_self_apply (S := X) (0 : Fin (n + 1)) s)

private lemma δ_one_cons (s : X _⦋n + 1⦌) (h : X.δ 0 u = initVertex s) :
    X.δ 1 (H.cons u s) = H.pre u s := by
  refine (H.δ_succ_pre u _ 0 (h.trans (initVertex_σ _ _).symm)).trans (congrArg (H.pre u) ?_)
  exact δ_comp_σ_succ_apply (S := X) (0 : Fin (n + 2)) s

private lemma δ_succ_succ_cons (s : X _⦋n + 1⦌) (j : Fin (n + 1)) (h : X.δ 0 u = initVertex s) :
    X.δ j.succ.succ (H.cons u s) = H.cons u (X.δ j.succ s) := by
  refine (H.δ_succ_pre u _ j.succ (h.trans (initVertex_σ _ _).symm)).trans (congrArg (H.pre u) ?_)
  exact δ_comp_σ_of_gt_apply (S := X) (i := j.succ) (j := (0 : Fin (n + 1))) (by simp) s

private lemma initVertex_cons (s : X _⦋n⦌) (h : X.δ 0 u = initVertex s) :
    initVertex (H.cons u s) = X.δ 1 u :=
  H.initVertex_pre _ _ (h.trans (initVertex_σ _ _).symm)

lemma initEdge_cons (s : X _⦋n⦌) (h : X.δ 0 u = initVertex s) : initEdge (H.cons u s) = u := by
  rw [cons, H.initEdge_pre _ _ (h.trans (initVertex_σ _ _).symm), initEdge_σ_zero, ← h, H.pre_σ]

lemma cons_id (s : X _⦋n⦌) : H.cons (X.σ 0 (initVertex s)) s = X.σ 0 s := by
  have := H.pre_id (X.σ 0 s)
  rwa [initVertex_σ] at this

private lemma σ_succ_cons (s : X _⦋n⦌) (j : Fin (n + 1)) (h : X.δ 0 u = initVertex s) :
    X.σ j.succ (H.cons u s) = H.cons u (X.σ j s) := by
  refine (H.σ_succ_pre u _ j (h.trans (initVertex_σ _ _).symm)).trans (congrArg (H.pre u) ?_)
  exact (σ_comp_σ_apply (S := X) (i := (0 : Fin (n + 1))) (j := j) (Fin.zero_le _) s).symm

lemma pre_cons (w : X _⦋1⦌) (s : X _⦋n⦌) (h : X.δ 0 w = initVertex s) (h' : X.δ 0 v = X.δ 1 w) :
    H.pre v (H.cons w s) = H.cons (H.pre v w) s :=
  H.pre_pre _ _ _ (h.trans (initVertex_σ _ _).symm) h'

lemma δ_zero_pre_edge (w : X _⦋1⦌) (h : X.δ 0 v = X.δ 1 w) : X.δ 0 (H.pre v w) = X.δ 0 w :=
  H.δ_zero_pre _ _ (h.trans (initVertex_edge _).symm)

lemma cons_injective {s : X _⦋n⦌} (h : X.δ 0 u = initVertex s) (h' : X.δ 0 v = initVertex s)
    (e : H.cons u s = H.cons v s) : u = v := by
  rw [← H.initEdge_cons u s h, e, H.initEdge_cons v s h']

end cons

/- A simplex is strict if it is given by the head action from its first edge and the face opposite
to its first vertex. -/
@[expose]
def Strict {n : ℕ} (x : X _⦋n + 1⦌) : Prop :=
  X.δ 0 (initEdge x) = initVertex (X.δ 0 x) ∧ x = H.cons (initEdge x) (X.δ 0 x)

lemma strict_cons {n : ℕ} (u : X _⦋1⦌) (s : X _⦋n⦌) (h : X.δ 0 u = initVertex s) :
    H.Strict (H.cons u s) := by
  rw [Strict, H.initEdge_cons _ _ h, H.δ_zero_cons _ _ h]
  exact ⟨h, rfl⟩

lemma strict_σ_zero {n : ℕ} (s : X _⦋n⦌) : H.Strict (X.σ 0 s) := by
  rw [← H.cons_id]
  exact H.strict_cons _ _ (δ_comp_σ_self_apply (S := X) (0 : Fin 1) _)

end HeadAction

lemma exists_σ_eq_of_mem_degenerate {n : ℕ} {x : X _⦋n + 1⦌} (hx : x ∈ X.degenerate (n + 1)) :
    ∃ (j : Fin (n + 1)) (y : X _⦋n⦌), X.σ j y = x := by
  rwa [X.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hx

lemma HeadAction.cons_mem_degenerate (H : HeadAction X) {n : ℕ} (u : X _⦋1⦌) (s : X _⦋n⦌)
    (h : X.δ 0 u = initVertex s) (hs : s ∈ X.degenerate n) :
    H.cons u s ∈ X.degenerate (n + 1) := by
  obtain _ | n := n
  · simp at hs
  · obtain ⟨j, y, rfl⟩ := exists_σ_eq_of_mem_degenerate hs
    rw [← H.σ_succ_cons u y j (h.trans (initVertex_σ _ _))]
    exact X.σ_mem_degenerate _ _

/- A system of canonical forms for a head action: every simplex `x` of positive dimension has a
canonical form `can x`, with the same face opposite to the first vertex, from which `x` is obtained
by composition with the edge `res x`. A strict simplex `x` has the canonical form `X.σ 0 (X.δ 0 x)`,
and two nondegenerate simplices which are not strict and have the same face opposite to the first
vertex have the same canonical form. -/
structure CanSystem (H : HeadAction X) where
  /- The canonical form of a simplex. -/
  can : ∀ {n : ℕ}, X _⦋n + 1⦌ → X _⦋n + 1⦌
  /- The edge from which a simplex is obtained from its canonical form. -/
  res : ∀ {n : ℕ}, X _⦋n + 1⦌ → X _⦋1⦌
  δ_zero_can : ∀ {n : ℕ} (x : X _⦋n + 1⦌), X.δ 0 (can x) = X.δ 0 x
  δ_zero_res : ∀ {n : ℕ} (x : X _⦋n + 1⦌), X.δ 0 (res x) = initVertex (can x)
  pre_res : ∀ {n : ℕ} (x : X _⦋n + 1⦌), H.pre (res x) (can x) = x
  pre_inj : ∀ {n : ℕ} (x : X _⦋n + 1⦌) (u v : X _⦋1⦌), X.δ 0 u = initVertex (can x) →
    X.δ 0 v = initVertex (can x) → H.pre u (can x) = H.pre v (can x) → u = v
  can_pre : ∀ {n : ℕ} (x : X _⦋n + 1⦌) (v : X _⦋1⦌), X.δ 0 v = initVertex x →
    ∃ w, X.δ 0 w = initVertex (can x) ∧ can (H.pre v x) = H.pre w (can x)
  can_can : ∀ {n : ℕ} (x : X _⦋n + 1⦌), can (can x) = can x
  can_strict : ∀ {n : ℕ} (x : X _⦋n + 1⦌), H.Strict x → can x = X.σ 0 (X.δ 0 x)
  exists_path : ∀ {n : ℕ} (x : X _⦋n + 1⦌), ∃ w, X.δ 0 w = initVertex (can x) ∧
    H.pre w (can x) = X.σ 0 (X.δ 0 x)
  can_nonstrict : ∀ {n : ℕ} (x : X _⦋n + 1⦌), ¬ H.Strict x → x ∉ X.degenerate _ →
    ¬ H.Strict (can x) ∧ can x ∉ X.degenerate _
  can_unique : ∀ {n : ℕ} (x y : X _⦋n + 1⦌), X.δ 0 x = X.δ 0 y → ¬ H.Strict x → x ∉ X.degenerate _ →
    ¬ H.Strict y → y ∉ X.degenerate _ → can x = can y
  can_mem_degenerate : ∀ {n : ℕ} (x : X _⦋n + 1⦌), ¬ H.Strict x → x ∈ X.degenerate _ →
    can x ∈ X.degenerate _

namespace CanSystem
variable {H : HeadAction X} (S : CanSystem H)

/- A simplex is canonical if it is its own canonical form. -/
@[expose]
def IsCan {n : ℕ} (x : X _⦋n + 1⦌) : Prop := S.can x = x

open Classical in
/- For a canonical simplex `x` and an edge `v` with target the first vertex of `x`, an edge `w`
such that the canonical form of `H.pre v x` is `H.pre w x`. -/
noncomputable def mid {n : ℕ} (v : X _⦋1⦌) (x : X _⦋n + 1⦌) : X _⦋1⦌ :=
  if h : ∃ w, X.δ 0 w = initVertex x ∧ S.can (H.pre v x) = H.pre w x then h.choose else v

open Classical in
/- For a canonical simplex `x`, an edge `w` such that `H.pre w x` is the degenerate simplex
`X.σ 0 (X.δ 0 x)`. -/
noncomputable def path (_S : CanSystem H) {n : ℕ} (x : X _⦋n + 1⦌) : X _⦋1⦌ :=
  if h : ∃ w, X.δ 0 w = initVertex x ∧ H.pre w x = X.σ 0 (X.δ 0 x) then h.choose
  else X.σ 0 (initVertex x)

section specs
variable {S}
variable {n : ℕ} {x : X _⦋n + 1⦌} {u v : X _⦋1⦌}

private lemma IsCan.δ_zero_mid (hx : S.IsCan x) (h : X.δ 0 v = initVertex x) :
    X.δ 0 (S.mid v x) = initVertex x := by
  have := S.can_pre x v h
  rw [show S.can x = x from hx] at this
  rw [mid, dite_eq_left this]
  exact this.choose_spec.1

private lemma IsCan.can_pre_eq (hx : S.IsCan x) (h : X.δ 0 v = initVertex x) :
    S.can (H.pre v x) = H.pre (S.mid v x) x := by
  have := S.can_pre x v h
  rw [show S.can x = x from hx] at this
  rw [mid, dite_eq_left this]
  exact this.choose_spec.2

lemma IsCan.δ_zero_path (hx : S.IsCan x) : X.δ 0 (S.path x) = initVertex x := by
  have := S.exists_path x
  rw [show S.can x = x from hx] at this
  rw [path, dite_eq_left this]
  exact this.choose_spec.1

lemma IsCan.pre_path (hx : S.IsCan x) : H.pre (S.path x) x = X.σ 0 (X.δ 0 x) := by
  have := S.exists_path x
  rw [show S.can x = x from hx] at this
  rw [path, dite_eq_left this]
  exact this.choose_spec.2

private lemma IsCan.inj (hx : S.IsCan x) (hu : X.δ 0 u = initVertex x) (hv : X.δ 0 v = initVertex x)
    (h : H.pre u x = H.pre v x) : u = v := by
  apply S.pre_inj x <;> rw [show S.can x = x from hx] <;> assumption

lemma IsCan.eq_id (hx : S.IsCan x) (hu : X.δ 0 u = initVertex x) (h : H.pre u x = x) :
    u = X.σ 0 (initVertex x) :=
  hx.inj hu (δ_comp_σ_self_apply (S := X) (0 : Fin 1) _) (h.trans (H.pre_id x).symm)

end specs

variable (X) in
/- The possible values of the status of a simplex of dimension `n`. -/
inductive Status (n : ℕ) : Type u where
  /- The status of the simplices obtained from vertices by strict composition. -/
  | base
  /- The status of degenerate simplices. -/
  | deg
  /- The status of the simplices of type (II) attached to the canonical simplex `x`, for which the
  distinguished face of the simplex of type (I) is the face opposite to the first vertex. -/
  | s0 (k : ℕ) (x : X _⦋k + 1⦌)
  /- The status of the simplices of type (I), with the index `i` of the distinguished face. -/
  | one (i : ℕ)
  /- The status of the simplices of type (II) attached to a canonical simplex of dimension `k + 1`,
  with the simplex `y` of type (I) and the index `i` of its distinguished face. -/
  | two (k : ℕ) (y : X _⦋n + 1⦌) (i : ℕ)

open Classical in
/- The status of the strict simplex `H.cons v z`, given the status of `z`. -/
@[expose]
noncomputable def step {n : ℕ} (v : X _⦋1⦌) (z : X _⦋n⦌) (b : Status X n) : Status X (n + 1) :=
  match b with
  | .base => .base
  | .deg => .deg
  | .s0 k x => if H.pre v x = x then .deg else if S.can (H.pre v x) = H.pre v x then
        (if H.Strict (H.pre v x) then .one 0 else .s0 k (H.pre v x))
      else if S.can (H.pre v x) = x then .one 1 else
        .two k (H.cons (S.res (H.pre v x)) (H.cons (S.mid v x) z)) 1
  | .one i => if v = X.σ 0 (initVertex z) then .deg else .one (i + 1)
  | .two k y i => if v = X.σ 0 (initVertex z) then .deg else .two k (H.cons v y) (i + 1)

open Classical in
/- The status of a simplex, defined by induction on its dimension. -/
@[expose]
noncomputable def status (n : ℕ) (z : X _⦋n⦌) : Status X n :=
  match n, z with
  | 0, _ => .base
  | n + 1, z => if H.Strict z then S.step (initEdge z) (X.δ 0 z) (status n (X.δ 0 z)) else
      if z ∈ X.degenerate _ then .deg else if S.can z = z then .s0 n z else
        .two n (H.cons (S.res z) (S.can z)) 1

section
variable {n : ℕ}

lemma status_cons (v : X _⦋1⦌) (z : X _⦋n⦌) (h : X.δ 0 v = initVertex z) :
    S.status (n + 1) (H.cons v z) = S.step v z (S.status n z) := by
  rw [status, ite_eq_left (H.strict_cons v z h), H.initEdge_cons v z h, H.δ_zero_cons v z h]

lemma strict_elim {z : X _⦋n + 1⦌} (hz : H.Strict z) :
    ∃ (v : X _⦋1⦌) (z' : X _⦋n⦌), X.δ 0 v = initVertex z' ∧ z = H.cons v z' :=
  ⟨_, _, hz.1, hz.2⟩

lemma status_nonstrict {z : X _⦋n + 1⦌} (hz : ¬ H.Strict z) (hd : z ∉ X.degenerate _) :
    (S.can z = z → S.status (n + 1) z = .s0 n z) ∧
      (S.can z ≠ z → S.status (n + 1) z = .two n (H.cons (S.res z) (S.can z)) 1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [status, ite_eq_right hz, ite_eq_right hd, ite_eq_left h]
  · rw [status, ite_eq_right hz, ite_eq_right hd, ite_eq_right h]

lemma δ_zero_id (x : X _⦋0⦌) : X.δ 0 (X.σ 0 x) = x := δ_comp_σ_self_apply (S := X) (0 : Fin 1) _

lemma s0_inv {z : X _⦋n⦌} {k : ℕ} {x : X _⦋k + 1⦌} (h : S.status n z = .s0 k x) :
    S.IsCan x ∧ ¬ H.Strict x ∧ initVertex z = initVertex x ∧ k < n := by
  induction n generalizing k with
  | zero => simp [status] at h
  | succ n ih =>
    by_cases hz : H.Strict z
    · obtain ⟨v, z, hv, rfl⟩ := strict_elim hz
      rw [S.status_cons v z hv] at h
      cases hb : S.status n z with
      | base | deg | one i | two k y i =>
        rw [hb] at h; simp only [step] at h; first | (split_ifs at h) | (cases h)
      | s0 k' x' =>
        rw [hb] at h; simp only [step] at h
        obtain ⟨h₁, h₂, h₃, h₄⟩ := ih hb
        split_ifs at h with a b c d
        obtain ⟨rfl, hx⟩ := Status.s0.inj h
        obtain rfl := eq_of_heq hx
        refine ⟨b, c, ?_, h₄.trans (Nat.lt_succ_self _)⟩
        rw [H.initVertex_cons _ _ hv, H.initVertex_pre _ _ (hv.trans h₃)]
    · by_cases hd : z ∈ X.degenerate _
      · rw [status, ite_eq_right hz, ite_eq_left hd] at h; cases h
      by_cases hc : S.can z = z
      · rw [(S.status_nonstrict hz hd).1 hc] at h
        obtain ⟨rfl, hx⟩ := Status.s0.inj h
        obtain rfl := eq_of_heq hx
        exact ⟨hc, hz, rfl, Nat.lt_succ_self _⟩
      · rw [(S.status_nonstrict hz hd).2 hc] at h; cases h

lemma two_inv {z : X _⦋n⦌} {k i : ℕ} {y : X _⦋n + 1⦌} (h : S.status n z = .two k y i) :
    k < n ∧ 1 ≤ i := by
  induction n generalizing i with
  | zero => simp [status] at h
  | succ n ih =>
    by_cases hz : H.Strict z
    · obtain ⟨v, z, hv, rfl⟩ := strict_elim hz
      rw [S.status_cons v z hv] at h
      cases hb : S.status n z with
      | base | deg | one i =>
        rw [hb] at h; simp only [step] at h; first | (split_ifs at h) | (cases h)
      | two k y i =>
        rw [hb] at h; simp only [step] at h; split_ifs at h
        cases h
        exact ⟨(ih hb).1.trans (Nat.lt_succ_self _), Nat.succ_pos _⟩
      | s0 k' x' =>
        rw [hb] at h; simp only [step] at h; split_ifs at h
        cases h
        exact ⟨(S.s0_inv hb).2.2.2.trans (Nat.lt_succ_self _), le_rfl⟩
    · by_cases hd : z ∈ X.degenerate _
      · rw [status, ite_eq_right hz, ite_eq_left hd] at h; cases h
      by_cases hc : S.can z = z
      · rw [(S.status_nonstrict hz hd).1 hc] at h; cases h
      · rw [(S.status_nonstrict hz hd).2 hc] at h; cases h
        exact ⟨Nat.lt_succ_self _, le_rfl⟩

lemma status_of_mem_degenerate {z : X _⦋n⦌} (hz : z ∈ X.degenerate _) :
    S.status n z = .deg ∨ S.status n z = .base := by
  induction n with
  | zero => simp at hz
  | succ n ih =>
    obtain ⟨j, y, rfl⟩ := exists_σ_eq_of_mem_degenerate hz
    obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
    · rw [← H.cons_id, S.status_cons _ _ (δ_zero_id _)]
      cases hb : S.status n y with
      | base => exact .inr rfl
      | deg => exact .inl rfl
      | one i => left; simp [step]
      | two k y i => left; simp [step]
      | s0 k x =>
        left
        have := (S.s0_inv hb).2.2.1
        simp [step, this, H.pre_id]
    · obtain _ | n := n
      · exact j.elim0
      by_cases hy : H.Strict y
      · obtain ⟨v, y, hv, rfl⟩ := strict_elim hy
        rw [H.σ_succ_cons _ _ _ hv, S.status_cons _ _ (hv.trans (initVertex_σ _ _).symm)]
        obtain h | h := ih (X.σ_mem_degenerate j y) <;> rw [h] <;> simp [step]
      · have hz : ¬ H.Strict (X.σ j.succ y) := by
          intro hz
          obtain ⟨u, t, hu, h⟩ := strict_elim hz
          apply hy
          have h₁ : y = X.δ j.succ.succ (H.cons u t) := by
            rw [← h]; exact (δ_comp_σ_succ_apply (S := X) j.succ y).symm
          rw [h₁, H.δ_succ_succ_cons u t j hu]
          exact H.strict_cons _ _ (hu.trans (initVertex_δ_succ _ _).symm)
        left
        rw [status, ite_eq_right hz, ite_eq_left (X.σ_mem_degenerate _ _)]

/- The parameters of a status are smaller than `(k, i)` for the lexicographic order. The parameters
of `s0 k x` are `(k, 0)`, and there is no condition for the values `base`, `deg` and `one`. -/
@[expose]
def Small (b : Status X n) (k i : ℕ) : Prop :=
  match b with
  | .base => True
  | .deg => True
  | .one _ => True
  | .s0 k' _ => k' < k ∨ (k' = k ∧ 0 < i)
  | .two k' _ i' => k' < k ∨ (k' = k ∧ i' < i)

private lemma small_status (z : X _⦋n⦌) (i : ℕ) : Small (S.status n z) n i := by
  cases hb : S.status n z with
  | base | deg | one i => trivial
  | s0 k x => exact .inl (S.s0_inv hb).2.2.2
  | two k y i => exact .inl (S.two_inv hb).1

private lemma small_of_mem_degenerate {z : X _⦋n⦌} (hz : z ∈ X.degenerate _) (k i : ℕ) :
    Small (S.status n z) k i := by
  obtain h | h := S.status_of_mem_degenerate hz <;> rw [h] <;> trivial

private lemma Small.mono {b : Status X n} {k i i' : ℕ} (h : Small b k i) (hi : i ≤ i') :
    Small b k i' := by
  cases b with
  | base | deg | one i => trivial
  | s0 k' x => exact h.imp_right fun h => ⟨h.1, h.2.trans_le hi⟩
  | two k' y j => exact h.imp_right fun h => ⟨h.1, h.2.trans_le hi⟩

private lemma small_cons_s0 (v : X _⦋1⦌) (z : X _⦋n⦌) (hv : X.δ 0 v = initVertex z) {k : ℕ}
    {x : X _⦋k + 1⦌} (h : S.status n z = .s0 k x) {k' : ℕ} (hk : k ≤ k') :
    Small (S.status (n + 1) (H.cons v z)) k' (if k = k' then 2 else 0) := by
  rw [S.status_cons v z hv, h]
  simp only [step]
  split_ifs <;> simp [Small] <;> omega

private lemma small_cons (v : X _⦋1⦌) (z : X _⦋n⦌) (hv : X.δ 0 v = initVertex z) {k i : ℕ}
    (h : Small (S.status n z) k i) :
    Small (S.status (n + 1) (H.cons v z)) k (if i = 0 then 0 else i + 1) := by
  cases hb : S.status n z with
  | base | deg | one i => rw [S.status_cons v z hv, hb]; simp only [step]; split_ifs <;> trivial
  | s0 k' x =>
    rw [hb] at h
    have := S.small_cons_s0 v z hv hb (k' := k) (by simp only [Small] at h; omega)
    refine Small.mono this ?_
    simp only [Small] at h
    split_ifs <;> omega
  | two k' y j =>
    rw [hb] at h
    rw [S.status_cons v z hv, hb]; simp only [step]
    split_ifs <;> simp [Small] at h ⊢ <;> omega

private lemma mem_degenerate_of_can {x c : X _⦋n + 1⦌} (hx : S.IsCan x) (hxs : ¬ H.Strict x)
    (hxd : x ∉ X.degenerate _) (hc : S.IsCan c) (h : X.δ 0 c = X.δ 0 x) (hne : c ≠ x) :
    c ∈ X.degenerate _ := by
  by_contra hd
  by_cases hs : H.Strict c
  · apply hd
    rw [← show S.can c = c from hc, S.can_strict c hs]
    exact X.σ_mem_degenerate _ _
  · apply hne
    rw [← show S.can c = c from hc, ← show S.can x = x from hx]
    exact S.can_unique _ _ h hs hd hxs hxd

lemma status_path {z : X _⦋n⦌} {k : ℕ} {x : X _⦋k + 1⦌} (h : S.status n z = .s0 k x) {v : X _⦋1⦌}
    (hv : X.δ 0 v = initVertex x) (h' : H.pre v x = X.σ 0 (X.δ 0 x)) :
    S.status (n + 1) (H.cons v z) = .one 0 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := S.s0_inv h
  rw [S.status_cons v z (hv.trans h₃.symm), h]
  simp only [step]
  have hs : H.Strict (H.pre v x) := by rw [h']; exact H.strict_σ_zero _
  rw [ite_eq_right (fun e => h₂ (by rw [e] at hs; exact hs)), ite_eq_left, ite_eq_left hs]
  rw [S.can_strict _ hs, H.δ_zero_pre _ _ hv, h']

private lemma s0_cases {z : X _⦋n + 1⦌} {k : ℕ} {x : X _⦋k + 1⦌}
    (h : S.status (n + 1) z = .s0 k x) :
    (¬ H.Strict z ∧ z ∉ X.degenerate _ ∧ (Status.s0 k x : Status X (n + 1)) = .s0 n z) ∨
      ∃ (v : X _⦋1⦌) (z' : X _⦋n⦌) (x' : X _⦋k + 1⦌), X.δ 0 v = initVertex z' ∧
        z = H.cons v z' ∧ S.status n z' = .s0 k x' ∧ x = H.pre v x' ∧ x ≠ x' := by
  by_cases hz : H.Strict z
  · right
    obtain ⟨v, z, hv, rfl⟩ := strict_elim hz
    rw [S.status_cons v z hv] at h
    cases hb : S.status n z with
    | base | deg | one i | two k y i =>
      rw [hb] at h; simp only [step] at h; first | (split_ifs at h) | (cases h)
    | s0 k' x' =>
      rw [hb] at h; simp only [step] at h
      split_ifs at h with a b c d
      obtain ⟨rfl, hx⟩ := Status.s0.inj h
      obtain rfl := eq_of_heq hx
      exact ⟨v, z, x', hv, rfl, hb, rfl, a⟩
  · left
    by_cases hd : z ∈ X.degenerate _
    · rw [status, ite_eq_right hz, ite_eq_left hd] at h; cases h
    by_cases hc : S.can z = z
    · rw [(S.status_nonstrict hz hd).1 hc] at h
      exact ⟨hz, hd, h.symm⟩
    · rw [(S.status_nonstrict hz hd).2 hc] at h; cases h

private lemma status_s0_cons {z : X _⦋n⦌} {k : ℕ} {x : X _⦋k + 1⦌} (h : S.status n z = .s0 k x)
    {v : X _⦋1⦌} (hv : X.δ 0 v = initVertex x) (hc : S.IsCan (H.pre v x))
    (hs : ¬ H.Strict (H.pre v x)) (hne : H.pre v x ≠ x) :
    S.status (n + 1) (H.cons v z) = .s0 k (H.pre v x) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := S.s0_inv h
  rw [S.status_cons v z (hv.trans h₃.symm), h]
  simp only [step]
  rw [ite_eq_right hne, ite_eq_left (show S.can _ = _ from hc), ite_eq_right hs]

private lemma status_s0_deg {z : X _⦋n⦌} {k : ℕ} {x : X _⦋k + 1⦌} (h : S.status n z = .s0 k x)
    {v : X _⦋1⦌} (hv : X.δ 0 v = initVertex x) (he : H.pre v x = x) :
    S.status (n + 1) (H.cons v z) = .deg := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := S.s0_inv h
  rw [S.status_cons v z (hv.trans h₃.symm), h]
  simp only [step]
  rw [ite_eq_left he]

private lemma s0_face {z : X _⦋n + 1⦌} {k : ℕ} {x : X _⦋k + 1⦌} (h : S.status (n + 1) z = .s0 k x)
    (j : Fin (n + 1)) :
    S.status n (X.δ j.succ z) = .s0 k x ∨ Small (S.status n (X.δ j.succ z)) k 0 := by
  induction n generalizing x with
  | zero =>
    right
    have := (S.s0_inv h).2.2.2
    trivial
  | succ n ih =>
    obtain ⟨hz, hd, he⟩ | ⟨w, z, x₁, hw, rfl, hz, rfl, hne⟩ := S.s0_cases h
    · obtain ⟨rfl, hx⟩ := Status.s0.inj he
      exact .inr (S.small_status _ _)
    obtain ⟨h₁, h₂, h₃, h₄⟩ := S.s0_inv h
    obtain ⟨k₁, k₂, k₃, k₄⟩ := S.s0_inv hz
    have hw' := hw.trans k₃
    obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
    · change S.status _ (X.δ 1 _) = _ ∨ Small (S.status _ (X.δ 1 _)) _ _
      rw [H.δ_one_cons _ _ hw]
      obtain ⟨hz', hd', he⟩ | ⟨w₁, z₂, x₂, hw₁, rfl, hz₂, rfl, hne₂⟩ := S.s0_cases hz
      · obtain ⟨rfl, hx⟩ := Status.s0.inj he
        obtain rfl := eq_of_heq hx
        right
        exact S.small_of_mem_degenerate
          (S.mem_degenerate_of_can k₁ k₂ hd' h₁ (H.δ_zero_pre _ _ hw) hne) _ _
      · obtain ⟨m₁, m₂, m₃, m₄⟩ := S.s0_inv hz₂
        have hw₁' := hw₁.trans m₃
        have hww : X.δ 0 w = X.δ 1 w₁ := by rw [hw, H.initVertex_cons _ _ hw₁]
        have hp : X.δ 0 (H.pre w w₁) = initVertex x₂ := (H.δ_zero_pre_edge _ _ hww).trans hw₁'
        have e : H.pre w (H.pre w₁ x₂) = H.pre (H.pre w w₁) x₂ := H.pre_pre _ _ _ hw₁' hww
        rw [H.pre_cons _ _ _ hw₁ hww]
        by_cases hx : H.pre (H.pre w w₁) x₂ = x₂
        · right; rw [S.status_s0_deg hz₂ hp hx]; trivial
        · left
          rw [e] at h₁ h₂ ⊢
          exact S.status_s0_cons hz₂ hp h₁ h₂ hx
    · rw [H.δ_succ_succ_cons _ _ _ hw]
      have hwj : X.δ 0 w = initVertex (X.δ j.succ z) := hw.trans (initVertex_δ_succ _ _).symm
      obtain hj | hj := ih hz j
      · left; exact S.status_s0_cons hj hw' h₁ h₂ hne
      · right; simpa using S.small_cons w _ hwj hj

private lemma status_one_of {z : X _⦋n⦌} {k : ℕ} {x : X _⦋k + 1⦌} (h : S.status n z = .s0 k x)
    {v : X _⦋1⦌} (hv : X.δ 0 v = initVertex x) (hc : S.can (H.pre v x) = x) (hne : H.pre v x ≠ x) :
    S.status (n + 1) (H.cons v z) = .one 1 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := S.s0_inv h
  rw [S.status_cons v z (hv.trans h₃.symm), h]
  simp only [step]
  rw [ite_eq_right hne, ite_eq_right (fun e => hne (e.symm.trans hc)), ite_eq_left hc]

private lemma status_one_succ {y : X _⦋n⦌} {i : ℕ} (h : S.status n y = .one i) {v : X _⦋1⦌}
    (hv : X.δ 0 v = initVertex y) (hne : v ≠ X.σ 0 (initVertex y)) :
    S.status (n + 1) (H.cons v y) = .one (i + 1) := by
  rw [S.status_cons v y hv, h]
  simp only [step]
  rw [ite_eq_right hne]

private lemma small_one_cons {y : X _⦋n⦌} {i : ℕ} (h : S.status n y = .one i) {v : X _⦋1⦌}
    (hv : X.δ 0 v = initVertex y) (k i' : ℕ) : Small (S.status (n + 1) (H.cons v y)) k i' := by
  rw [S.status_cons v y hv, h]
  simp only [step]
  split_ifs <;> trivial

lemma path_face {z : X _⦋n + 1⦌} {k : ℕ} {x : X _⦋k + 1⦌} (h : S.status (n + 1) z = .s0 k x)
    (j : Fin (n + 2)) : Small (S.status (n + 1) (X.δ j.succ (H.cons (S.path x) z))) k 0 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := S.s0_inv h
  have hp : X.δ 0 (S.path x) = initVertex z := h₁.δ_zero_path.trans h₃.symm
  obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
  · change Small (S.status _ (X.δ 1 _)) _ _
    rw [H.δ_one_cons _ _ hp]
    obtain ⟨hz, hd, he⟩ | ⟨w, z, x₁, hw, rfl, hz, rfl, hne⟩ := S.s0_cases h
    · obtain ⟨rfl, hx⟩ := Status.s0.inj he
      obtain rfl := eq_of_heq hx
      rw [h₁.pre_path]
      exact S.small_of_mem_degenerate (X.σ_mem_degenerate _ _) _ _
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := S.s0_inv hz
      have hww : X.δ 0 (S.path (H.pre w x₁)) = X.δ 1 w := by rw [hp, H.initVertex_cons _ _ hw]
      rw [H.pre_cons _ _ _ hw hww,
        S.status_path hz ((H.δ_zero_pre_edge _ _ hww).trans (hw.trans k₃))]
      · trivial
      · rw [← H.pre_pre _ _ _ (hw.trans k₃) hww, h₁.pre_path, H.δ_zero_pre _ _ (hw.trans k₃)]
  · rw [H.δ_succ_succ_cons _ _ _ hp]
    have hpj : X.δ 0 (S.path x) = initVertex (X.δ j.succ z) := hp.trans (initVertex_δ_succ _ _).symm
    obtain hj | hj := S.s0_face h j
    · rw [S.status_path hj h₁.δ_zero_path h₁.pre_path]; trivial
    · simpa using S.small_cons _ _ hpj hj

private lemma status_mid {z : X _⦋n⦌} {k : ℕ} {x : X _⦋k + 1⦌} (h : S.status n z = .s0 k x)
    {v : X _⦋1⦌} (hv : X.δ 0 v = initVertex x) (hne : S.can (H.pre v x) ≠ x) :
    (H.Strict (S.can (H.pre v x)) ∧ S.status (n + 1) (H.cons (S.mid v x) z) = .one 0) ∨
    (¬ H.Strict (S.can (H.pre v x)) ∧
      S.status (n + 1) (H.cons (S.mid v x) z) = .s0 k (S.can (H.pre v x))) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := S.s0_inv h
  by_cases hs : H.Strict (S.can (H.pre v x))
  · refine .inl ⟨hs, S.status_path h (h₁.δ_zero_mid hv) ?_⟩
    rw [← h₁.can_pre_eq hv, ← S.can_can, S.can_strict _ hs, S.δ_zero_can, H.δ_zero_pre _ _ hv]
  · refine .inr ⟨hs, ?_⟩
    have e := h₁.can_pre_eq hv
    rw [e] at hs hne ⊢
    refine S.status_s0_cons h (h₁.δ_zero_mid hv) ?_ hs hne
    rw [IsCan, ← e, S.can_can]

private lemma pre_res_mid {k : ℕ} {x : X _⦋k + 1⦌} (hx : S.IsCan x) {v : X _⦋1⦌}
    (hv : X.δ 0 v = initVertex x) :
    X.δ 0 (S.res (H.pre v x)) = X.δ 1 (S.mid v x) ∧ H.pre (S.res (H.pre v x)) (S.mid v x) = v := by
  have e := hx.can_pre_eq hv
  have h : X.δ 0 (S.res (H.pre v x)) = X.δ 1 (S.mid v x) := by
    rw [S.δ_zero_res, e, H.initVertex_pre _ _ (hx.δ_zero_mid hv)]
  refine ⟨h, hx.inj ((H.δ_zero_pre_edge _ _ h).trans (hx.δ_zero_mid hv)) hv ?_⟩
  rw [← H.pre_pre _ _ _ (hx.δ_zero_mid hv) h, ← e, S.pre_res]

lemma two_spec {z : X _⦋n⦌} {k i : ℕ} {y : X _⦋n + 1⦌} (h : S.status n z = .two k y i) :
    S.status (n + 1) y = .one i ∧ initVertex y = initVertex z ∧
      ∃ hi : i < n + 2, X.δ ⟨i, hi⟩ y = z := by
  induction n generalizing i with
  | zero => simp [status] at h
  | succ n ih =>
    by_cases hz : H.Strict z
    · obtain ⟨v, z, hv, rfl⟩ := strict_elim hz
      rw [S.status_cons v z hv] at h
      cases hb : S.status n z with
      | base | deg | one i =>
        rw [hb] at h; simp only [step] at h; first | (split_ifs at h) | (cases h)
      | two k y i =>
        rw [hb] at h; simp only [step] at h; split_ifs at h with hvne
        cases h
        obtain ⟨h₁, h₂, hi, h₃⟩ := ih hb
        have hi1 := (S.two_inv hb).2
        obtain ⟨i, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
        have hvy : X.δ 0 v = initVertex y := hv.trans h₂.symm
        refine ⟨S.status_one_succ h₁ hvy (by rwa [h₂]), ?_, by omega, ?_⟩
        · rw [H.initVertex_cons _ _ hvy, H.initVertex_cons _ _ hv]
        · exact (H.δ_succ_succ_cons v y ⟨i, by omega⟩ hvy).trans (congrArg _ h₃)
      | s0 k' x =>
        rw [hb] at h; simp only [step] at h; split_ifs at h with a b c d
        obtain ⟨rfl, hy, rfl⟩ := Status.two.inj h
        obtain rfl := hy
        obtain ⟨h₁, h₂, h₃, h₄⟩ := S.s0_inv hb
        have hv' := hv.trans h₃
        obtain ⟨e₁, e₂⟩ := S.pre_res_mid h₁ hv'
        have hm : X.δ 0 (S.mid v x) = initVertex z := (h₁.δ_zero_mid hv').trans h₃.symm
        have hr : X.δ 0 (S.res (H.pre v x)) = initVertex (H.cons (S.mid v x) z) := by
          rw [H.initVertex_cons _ _ hm, e₁]
        refine ⟨?_, ?_, by omega, ?_⟩
        · obtain ⟨hs, h₅⟩ | ⟨hs, h₅⟩ := S.status_mid hb hv' d
          · refine S.status_one_succ h₅ hr fun e => b ?_
            have := S.pre_res (H.pre v x)
            rw [e, ← hr, S.δ_zero_res, H.pre_id] at this
            exact this
          · refine S.status_one_of h₅ (S.δ_zero_res _) ?_ ?_
            · rw [S.pre_res]
            · rw [S.pre_res]; exact fun e => b e.symm
        · rw [H.initVertex_cons _ _ hr, H.initVertex_cons _ _ hv,
            ← H.initVertex_pre _ _ (S.δ_zero_res (H.pre v x)), S.pre_res,
            H.initVertex_pre _ _ hv']
        · change X.δ 1 _ = _
          rw [H.δ_one_cons _ _ hr, H.pre_cons _ _ _ hm e₁, e₂]
    · by_cases hd : z ∈ X.degenerate _
      · rw [status, ite_eq_right hz, ite_eq_left hd] at h; cases h
      by_cases hc : S.can z = z
      · rw [(S.status_nonstrict hz hd).1 hc] at h; cases h
      · rw [(S.status_nonstrict hz hd).2 hc] at h; cases h
        obtain ⟨h₁, h₂⟩ := S.can_nonstrict z hz hd
        have ht := (S.status_nonstrict h₁ h₂).1 (S.can_can z)
        refine ⟨S.status_one_of ht (S.δ_zero_res z) (by rw [S.pre_res])
          (by rw [S.pre_res]; exact fun e => hc e.symm), ?_, by omega, ?_⟩
        · rw [H.initVertex_cons _ _ (S.δ_zero_res z), ← H.initVertex_pre _ _ (S.δ_zero_res z),
            S.pre_res]
        · change X.δ 1 _ = _
          rw [H.δ_one_cons _ _ (S.δ_zero_res z), S.pre_res]

lemma one_spec {y : X _⦋n + 1⦌} {i : ℕ} (h : S.status (n + 1) y = .one i) :
    (i = 0 ∧ ∃ (k : ℕ) (x : X _⦋k + 1⦌), S.status n (X.δ 0 y) = .s0 k x ∧
      X.δ 0 (S.path x) = initVertex (X.δ 0 y) ∧ y = H.cons (S.path x) (X.δ 0 y)) ∨
    (1 ≤ i ∧ ∃ (hi : i < n + 2) (k : ℕ), S.status n (X.δ ⟨i, hi⟩ y) = .two k y i) := by
  induction n generalizing i with
  | zero =>
    exfalso
    by_cases hz : H.Strict y
    · obtain ⟨v, z, hv, rfl⟩ := strict_elim hz
      rw [S.status_cons v z hv] at h
      simp [status, step] at h
    · by_cases hd : y ∈ X.degenerate _
      · rw [status, ite_eq_right hz, ite_eq_left hd] at h; cases h
      by_cases hc : S.can y = y
      · rw [(S.status_nonstrict hz hd).1 hc] at h; cases h
      · rw [(S.status_nonstrict hz hd).2 hc] at h; cases h
  | succ n ih =>
    by_cases hz : H.Strict y
    · obtain ⟨v, z, hv, rfl⟩ := strict_elim hz
      rw [S.status_cons v z hv] at h
      cases hb : S.status (n + 1) z with
      | base | deg | two k y i =>
        rw [hb] at h; simp only [step] at h; first | (split_ifs at h) | (cases h)
      | one i₁ =>
        rw [hb] at h; simp only [step] at h; split_ifs at h with hvne
        cases h
        right
        obtain ⟨rfl, k, x, hz₂, hp, hz'⟩ | ⟨hi₁, hi, k, hz₂⟩ := ih hb
        · generalize X.δ 0 z = z₂ at hz₂ hp hz'
          subst hz'
          obtain ⟨h₁, h₂, h₃, h₄⟩ := S.s0_inv hz₂
          have hvp : X.δ 0 v = X.δ 1 (S.path x) := by rw [hv, H.initVertex_cons _ _ hp]
          have hpx := h₁.δ_zero_path
          refine ⟨le_rfl, by omega, k, ?_⟩
          change S.status _ (X.δ 1 _) = _
          have hvp' : X.δ 0 (H.pre v (S.path x)) = initVertex x :=
            (H.δ_zero_pre_edge _ _ hvp).trans hpx
          rw [H.δ_one_cons _ _ hv, H.pre_cons _ _ _ hp hvp, S.status_cons _ _ (hvp'.trans h₃.symm),
            hz₂]
          have hv0 : initVertex (X.δ 0 x) = X.δ 1 (S.path x) := by
            rw [← initVertex_σ 0, ← h₁.pre_path, H.initVertex_pre _ _ hpx]
          have hvs : X.δ 0 v = initVertex (X.δ 0 x) := hvp.trans hv0.symm
          have e : H.pre (H.pre v (S.path x)) x = H.cons v (X.δ 0 x) := by
            rw [← H.pre_pre _ _ _ hpx hvp, h₁.pre_path]; rfl
          have hs : H.Strict (H.cons v (X.δ 0 x)) := H.strict_cons _ _ hvs
          have hC : S.can (H.cons v (X.δ 0 x)) = X.σ 0 (X.δ 0 x) := by
            rw [S.can_strict _ hs, H.δ_zero_cons _ _ hvs]
          have hC' : S.can (H.cons v (X.δ 0 x)) ≠ H.cons v (X.δ 0 x) := by
            rw [hC, ← H.cons_id]
            intro h'
            apply hvne
            rw [H.initVertex_cons _ _ hp, ← hv0]
            exact (H.cons_injective _ _ (δ_zero_id _) hvs h').symm
          have hCx : S.can (H.cons v (X.δ 0 x)) ≠ x := by
            rw [hC]; exact fun h' => h₂ (h' ▸ H.strict_σ_zero _)
          have hres : S.res (H.cons v (X.δ 0 x)) = v := by
            refine S.pre_inj (H.cons v (X.δ 0 x)) _ _ (S.δ_zero_res _)
              (by rw [hC, initVertex_σ]; exact hvs) ?_
            rw [S.pre_res, hC]; rfl
          have hmid : S.mid (H.pre v (S.path x)) x = S.path x := by
            refine h₁.inj (h₁.δ_zero_mid hvp') hpx ?_
            rw [← h₁.can_pre_eq hvp', e, hC, h₁.pre_path]
          simp only [step]
          rw [e, ite_eq_right (fun h' => h₂ (by rw [h'] at hs; exact hs)), ite_eq_right hC',
            ite_eq_right hCx, hres, hmid]
        · obtain ⟨m, rfl⟩ : ∃ m, i₁ = m + 1 := ⟨i₁ - 1, by omega⟩
          refine ⟨by omega, by omega, k, ?_⟩
          have hvm : X.δ 0 v = initVertex (X.δ ⟨m + 1, hi⟩ z) :=
            hv.trans (initVertex_δ_succ (⟨m, by omega⟩ : Fin (n + 1)) z).symm
          have e : X.δ ⟨m + 1 + 1, by omega⟩ (H.cons v z) = H.cons v (X.δ ⟨m + 1, hi⟩ z) :=
            H.δ_succ_succ_cons v z ⟨m, by omega⟩ hv
          rw [e, S.status_cons _ _ hvm, hz₂]
          simp only [step]
          rw [ite_eq_right]
          rwa [← hvm, hv]
      | s0 k x =>
        obtain ⟨h₁, h₂, h₃, h₄⟩ := S.s0_inv hb
        have hv' := hv.trans h₃
        rw [hb] at h; simp only [step] at h; split_ifs at h with a b c d
        · cases h
          left
          refine ⟨rfl, k, x, by rw [H.δ_zero_cons _ _ hv]; exact hb, ?_, ?_⟩
          · rw [H.δ_zero_cons _ _ hv, h₁.δ_zero_path, h₃]
          · rw [H.δ_zero_cons _ _ hv]
            congr 1
            refine h₁.inj hv' h₁.δ_zero_path ?_
            rw [h₁.pre_path, ← b, S.can_strict _ c, H.δ_zero_pre _ _ hv']
        · cases h
          right
          refine ⟨le_rfl, by omega, k, ?_⟩
          change S.status _ (X.δ 1 _) = _
          rw [H.δ_one_cons _ _ hv]
          have hres : S.res (H.pre v x) = v := by
            refine S.pre_inj (H.pre v x) _ _ (S.δ_zero_res _) (by rw [d]; exact hv') ?_
            rw [S.pre_res, d]
          obtain ⟨hz, hd, he⟩ | ⟨w, z, x₂, hw, rfl, hz, rfl, hne⟩ := S.s0_cases hb
          · obtain ⟨rfl, hx⟩ := Status.s0.inj he
            obtain rfl := eq_of_heq hx
            have hs' : ¬ H.Strict (H.pre v x) := fun hs' => h₂ (by
              rw [← d, S.can_strict _ hs']; exact H.strict_σ_zero _)
            have hd' : H.pre v x ∉ X.degenerate _ := fun hd' => hd (by
              rw [← d]; exact S.can_mem_degenerate _ hs' hd')
            rw [(S.status_nonstrict hs' hd').2 b, hres, d]
          · obtain ⟨k₁, k₂, k₃, k₄⟩ := S.s0_inv hz
            have hw' := hw.trans k₃
            have hvw : X.δ 0 v = X.δ 1 w := by rw [hv, H.initVertex_cons _ _ hw]
            have hvw' : X.δ 0 (H.pre v w) = initVertex x₂ := (H.δ_zero_pre_edge _ _ hvw).trans hw'
            have e : H.pre (H.pre v w) x₂ = H.pre v (H.pre w x₂) := (H.pre_pre _ _ _ hw' hvw).symm
            have hmid : S.mid (H.pre v w) x₂ = w := by
              refine k₁.inj (k₁.δ_zero_mid hvw') hw' ?_
              rw [← k₁.can_pre_eq hvw', e, d]
            rw [H.pre_cons _ _ _ hw hvw, S.status_cons _ _ (hvw'.trans k₃.symm), hz]
            simp only [step]
            rw [e, ite_eq_right, ite_eq_right b, ite_eq_right (by rw [d]; exact hne), hres, hmid]
            intro h'
            apply b
            rw [h']
            exact k₁
    · exfalso
      by_cases hd : y ∈ X.degenerate _
      · rw [status, ite_eq_right hz, ite_eq_left hd] at h; cases h
      by_cases hc : S.can y = y
      · rw [(S.status_nonstrict hz hd).1 hc] at h; cases h
      · rw [(S.status_nonstrict hz hd).2 hc] at h; cases h

private lemma two_pre {z : X _⦋n⦌} {k i : ℕ} {y : X _⦋n + 1⦌} (h : S.status n z = .two k y i)
    {v : X _⦋1⦌} (hv : X.δ 0 v = initVertex y) :
    Small (S.status (n + 1) (H.pre v y)) k (i + 1) := by
  obtain _ | n := n
  · simp [status] at h
  by_cases hz : H.Strict z
  · obtain ⟨w, z, hw, rfl⟩ := strict_elim hz
    rw [S.status_cons w z hw] at h
    cases hb : S.status n z with
    | base | deg | one i =>
      rw [hb] at h; simp only [step] at h; first | (split_ifs at h) | (cases h)
    | two k y i =>
      rw [hb] at h; simp only [step] at h; split_ifs at h with hvne
      cases h
      obtain ⟨h₁, h₂, -⟩ := S.two_spec hb
      have hwy : X.δ 0 w = initVertex y := hw.trans h₂.symm
      have hvw : X.δ 0 v = X.δ 1 w := by rw [hv, H.initVertex_cons _ _ hwy]
      rw [H.pre_cons _ _ _ hwy hvw]
      exact S.small_one_cons h₁ ((H.δ_zero_pre_edge _ _ hvw).trans hwy) _ _
    | s0 k' x =>
      rw [hb] at h; simp only [step] at h; split_ifs at h with a b c d
      obtain ⟨rfl, hy, rfl⟩ := Status.two.inj h
      obtain rfl := hy
      obtain ⟨h₁, h₂, h₃, h₄⟩ := S.s0_inv hb
      have hw' := hw.trans h₃
      obtain ⟨e₁, e₂⟩ := S.pre_res_mid h₁ hw'
      have hm : X.δ 0 (S.mid w x) = initVertex z := (h₁.δ_zero_mid hw').trans h₃.symm
      have hr : X.δ 0 (S.res (H.pre w x)) = initVertex (H.cons (S.mid w x) z) := by
        rw [H.initVertex_cons _ _ hm, e₁]
      have hvw : X.δ 0 v = X.δ 1 (S.res (H.pre w x)) := by rw [hv, H.initVertex_cons _ _ hr]
      have hvr := (H.δ_zero_pre_edge _ _ hvw).trans hr
      rw [H.pre_cons _ _ _ hr hvw]
      obtain ⟨hs, h₅⟩ | ⟨hs, h₅⟩ := S.status_mid hb hw' d
      · exact S.small_one_cons h₅ hvr _ _
      · simpa using S.small_cons_s0 _ _ hvr h₅ le_rfl
  · by_cases hd : z ∈ X.degenerate _
    · rw [status, ite_eq_right hz, ite_eq_left hd] at h; cases h
    by_cases hc : S.can z = z
    · rw [(S.status_nonstrict hz hd).1 hc] at h; cases h
    · rw [(S.status_nonstrict hz hd).2 hc] at h; cases h
      obtain ⟨h₁, h₂⟩ := S.can_nonstrict z hz hd
      have ht := (S.status_nonstrict h₁ h₂).1 (S.can_can z)
      have hr := S.δ_zero_res z
      have hvw : X.δ 0 v = X.δ 1 (S.res z) := by rw [hv, H.initVertex_cons _ _ hr]
      rw [H.pre_cons _ _ _ hr hvw]
      simpa using S.small_cons_s0 _ _ ((H.δ_zero_pre_edge _ _ hvw).trans hr) ht le_rfl

lemma two_face {z : X _⦋n⦌} {k i : ℕ} {y : X _⦋n + 1⦌} (h : S.status n z = .two k y i)
    (j : Fin (n + 2)) (hj : j.val ≠ i) : Small (S.status n (X.δ j y)) k i := by
  induction n generalizing i with
  | zero => simp [status] at h
  | succ n ih =>
    by_cases hz : H.Strict z
    · obtain ⟨v, z, hv, rfl⟩ := strict_elim hz
      rw [S.status_cons v z hv] at h
      cases hb : S.status n z with
      | base | deg | one i =>
        rw [hb] at h; simp only [step] at h; first | (split_ifs at h) | (cases h)
      | two k y i =>
        rw [hb] at h; simp only [step] at h; split_ifs at h with hvne
        cases h
        obtain ⟨h₁, h₂, -⟩ := S.two_spec hb
        have hi1 := (S.two_inv hb).2
        have hvy : X.δ 0 v = initVertex y := hv.trans h₂.symm
        obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
        · rw [H.δ_zero_cons _ _ hvy, h₁]; trivial
        obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
        · change Small (S.status _ (X.δ 1 _)) _ _
          rw [H.δ_one_cons _ _ hvy]
          exact S.two_pre hb hvy
        · rw [H.δ_succ_succ_cons _ _ _ hvy]
          have := S.small_cons v _ (hvy.trans (initVertex_δ_succ j y).symm)
            (ih hb j.succ (by simp at hj ⊢; omega))
          simpa [show i ≠ 0 by omega] using this
      | s0 k' x =>
        rw [hb] at h; simp only [step] at h; split_ifs at h with a b c d
        obtain ⟨rfl, hy, rfl⟩ := Status.two.inj h
        obtain rfl := hy
        obtain ⟨h₁, h₂, h₃, h₄⟩ := S.s0_inv hb
        have hv' := hv.trans h₃
        obtain ⟨e₁, e₂⟩ := S.pre_res_mid h₁ hv'
        have hmx := h₁.δ_zero_mid hv'
        have hm : X.δ 0 (S.mid v x) = initVertex z := hmx.trans h₃.symm
        have hr : X.δ 0 (S.res (H.pre v x)) = initVertex (H.cons (S.mid v x) z) := by
          rw [H.initVertex_cons _ _ hm, e₁]
        have hcc : S.IsCan (S.can (H.pre v x)) := S.can_can _
        have hce := h₁.can_pre_eq hv'
        have hrC := S.δ_zero_res (H.pre v x)
        have hone : ∀ {m : ℕ} {a : X _⦋m⦌}, S.status m a = .s0 k' (S.can (H.pre v x)) →
            S.status (m + 1) (H.cons (S.res (H.pre v x)) a) = .one 1 := fun ha =>
          S.status_one_of ha hrC (by rw [S.pre_res]) (by rw [S.pre_res]; exact fun e => b e.symm)
        obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
        · rw [H.δ_zero_cons _ _ hr]
          obtain ⟨hs, h₅⟩ | ⟨hs, h₅⟩ := S.status_mid hb hv' d <;> rw [h₅]
          · trivial
          · exact .inr ⟨rfl, Nat.one_pos⟩
        obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
        · exact absurd rfl hj
        rw [H.δ_succ_succ_cons _ _ _ hr]
        have hrj : X.δ 0 (S.res (H.pre v x)) = initVertex (X.δ j.succ (H.cons (S.mid v x) z)) :=
          hr.trans (initVertex_δ_succ _ _).symm
        obtain _ | n := n
        · exact absurd h₄ (Nat.not_lt_zero _)
        obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
        · change Small (S.status _ (H.cons _ (X.δ 1 _))) _ _
          change _ = initVertex (X.δ 1 _) at hrj
          rw [H.δ_one_cons _ _ hm] at hrj ⊢
          obtain ⟨hz', hd', he⟩ | ⟨w, z, x₂, hw, rfl, hz, rfl, hne⟩ := S.s0_cases hb
          · obtain ⟨rfl, hx⟩ := Status.s0.inj he
            obtain rfl := eq_of_heq hx
            refine S.small_of_mem_degenerate (H.cons_mem_degenerate _ _ hrj ?_) _ _
            rw [← hce]
            exact S.mem_degenerate_of_can h₁ h₂ hd' hcc
              (by rw [S.δ_zero_can, H.δ_zero_pre _ _ hv']) d
          · obtain ⟨k₁, k₂, k₃, k₄⟩ := S.s0_inv hz
            have hw' := hw.trans k₃
            have hmw : X.δ 0 (S.mid v (H.pre w x₂)) = X.δ 1 w := by
              rw [hm, H.initVertex_cons _ _ hw]
            have hq : X.δ 0 (H.pre (S.mid v (H.pre w x₂)) w) = initVertex x₂ :=
              (H.δ_zero_pre_edge _ _ hmw).trans hw'
            have e : H.pre (H.pre (S.mid v (H.pre w x₂)) w) x₂ = S.can (H.pre v (H.pre w x₂)) := by
              rw [hce]; exact (H.pre_pre _ _ _ hw' hmw).symm
            rw [H.pre_cons _ _ _ hw hmw] at hrj ⊢
            by_cases hcx : S.can (H.pre v (H.pre w x₂)) = x₂
            · refine (S.small_cons (i := 0) _ _ hrj ?_).mono (Nat.zero_le _)
              rw [S.status_s0_deg hz hq (e.trans hcx)]; trivial
            by_cases hs : H.Strict (S.can (H.pre v (H.pre w x₂)))
            · refine S.small_one_cons (S.status_path hz hq ?_) hrj _ _
              rw [e, ← hcc, S.can_strict _ hs, S.δ_zero_can, H.δ_zero_pre _ _ hv',
                H.δ_zero_pre _ _ hw']
            · rw [hone]
              · trivial
              · rw [← e] at hcc hs hcx ⊢
                exact S.status_s0_cons hz hq hcc hs hcx
        · rw [H.δ_succ_succ_cons _ _ _ hm] at hrj ⊢
          have hmj : X.δ 0 (S.mid v x) = initVertex (X.δ j.succ z) :=
            hm.trans (initVertex_δ_succ _ _).symm
          obtain hj' | hj' := S.s0_face hb j
          · obtain ⟨hs, h₅⟩ | ⟨hs, h₅⟩ := S.status_mid hj' hv' d
            · exact S.small_one_cons h₅ hrj _ _
            · rw [hone h₅]; trivial
          · have := S.small_cons _ _ hrj (S.small_cons _ _ hmj hj')
            exact Small.mono (by simpa using this) (Nat.zero_le _)
    · by_cases hd : z ∈ X.degenerate _
      · rw [status, ite_eq_right hz, ite_eq_left hd] at h; cases h
      by_cases hc : S.can z = z
      · rw [(S.status_nonstrict hz hd).1 hc] at h; cases h
      · rw [(S.status_nonstrict hz hd).2 hc] at h; cases h
        obtain ⟨h₁, h₂⟩ := S.can_nonstrict z hz hd
        have ht := (S.status_nonstrict h₁ h₂).1 (S.can_can z)
        have hr := S.δ_zero_res z
        obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
        · rw [H.δ_zero_cons _ _ hr, ht]
          exact .inr ⟨rfl, Nat.one_pos⟩
        obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
        · exact absurd rfl hj
        rw [H.δ_succ_succ_cons _ _ _ hr]
        have := S.small_cons _ _ (hr.trans (initVertex_δ_succ _ _).symm)
          (S.small_status (X.δ j.succ (S.can z)) 0)
        exact Small.mono (by simpa using this) (Nat.zero_le _)

end
end CanSystem

end SSet
