/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Schreier
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Group
import MathlibExt.GroupTheory.ThreeTranspositions.Internal.SteinerIncidence

/-!
# Fixed points on a distributive Steiner quasigroup

On a nontrivial distributive Steiner quasigroup, a finite 3-group preserving the operation
and fixing a point also fixes a second point, even if the underlying set is infinite.
-/

namespace MathlibExt.GroupTheory.ThreeTranspositions.Internal

variable {X : Type} {op : X → X → X}

private structure Steiner (op : X → X → X) : Prop where
  swap : ∀ u v, op u v = op v u
  cancel : ∀ u v, op u (op u v) = v
  dist : ∀ u v w, op u (op v w) = op (op u v) (op u w)

private lemma bridge (s : Steiner op) (a b c d : X) :
    op (op (op a c) (op b d)) (op c (op a d)) = op c (op b (op (op a b) (op c d))) := by
  apply Function.Involutive.injective (f := op c) (s.cancel c)
  rw [s.cancel, s.dist c, s.cancel, s.dist c, s.swap a c, s.cancel, ← s.dist a,
    s.swap _ d, s.dist d, s.swap b d, s.cancel, s.swap (op d c), s.swap d c,
    s.dist b (op a b), s.swap a b, s.cancel]

private lemma pairing (s : Steiner op) (a b c d : X) :
    op (op (op a d) (op b c)) (op (op a c) (op b d)) = op (op a b) (op c d) := by
  let r := op (op a b) (op c d)
  let u := op (op a c) (op b d)
  have one : op u (op c (op a d)) = op c (op b r) := bridge s a b c d
  have two : op u (op b (op a d)) = op b (op c r) := by
    have e := bridge s d c b a
    rw [s.swap d b, s.swap c a, s.swap (op b d), s.swap d a,
      s.swap d c, s.swap b a, s.swap (op c d)] at e
    exact e
  change op (op (op a d) (op b c)) u = r
  rw [s.swap _ u, s.dist (op a d), s.swap (op a d) b, s.swap (op a d) c,
    s.dist u, two, one]
  have e : op r (op c (op b r)) = op b (op c r) := by
    rw [s.dist, s.swap b r, s.cancel, s.swap r c, s.swap (op c r)]
  rw [← e, s.swap, s.swap r (op c (op b r)), s.cancel]

private def turn (op : X → X → X) (o a b x : X) :=
  op o (op a (op b (op o (op a (op b x)))))

private lemma conjugate (s : Steiner op) (a b x : X) :
    op (op a b) x = op a (op b (op a x)) := by
  rw [s.dist a b, s.cancel]

private lemma turn_pair (s : Steiner op) (o a b x : X) :
    op (op a b) (op o (turn op o a b x)) = op (op o a) (op b x) := by
  rw [turn, s.cancel, conjugate s a b, s.cancel, s.cancel,
    s.swap o a, conjugate s a o]

private lemma turn_preserves (s : Steiner op) (o a b x y : X) :
    turn op o a b (op x y) = op (turn op o a b x) (turn op o a b y) := by
  have step (u : X) {p q r : X} (h : p = op q r) : op u p = op (op u q) (op u r) :=
    (congrArg (op u) h).trans (s.dist _ _ _)
  exact step o (step a (step b (step o (step a (s.dist b x y)))))

private lemma turn_base (s : Steiner op) (o a b : X) : turn op o a b o = o := by
  have id : op o o = o := by
    apply Function.Involutive.injective (f := op (op o o)) (s.cancel (op o o))
    rw [← s.dist o o o, s.swap (op o o) o]
  unfold turn
  rw [s.swap b o, s.dist o a (op o b), s.cancel, s.swap (op o a) b, s.cancel,
    s.swap o a, s.cancel, id]

private lemma undo_turn (s : Steiner op) (o a b x : X) : turn op o b a (turn op o a b x) = x := by
  have comm (y : X) : op o (turn op o b a y) = turn op o b a (op o y) := by
    rw [turn_preserves s, turn_base s]
  apply Function.Involutive.injective (f := op o) (s.cancel o)
  rw [comm]
  simp only [turn, s.cancel]

/- The square of three point reflections fixes the base and cycles each point on a line. -/
private theorem triangleAction (swap : ∀ u v, op u v = op v u) (cancel : ∀ u v, op u (op u v) = v)
    (dist : ∀ u v w, op u (op v w) = op (op u v) (op u w)) (o a b : X) :
    let f := fun x => op o (op a (op b (op o (op a (op b x)))))
    f o = o ∧ (∀ x, f (f x) = op x (f x)) ∧ (∀ x, f (f (f x)) = x) ∧
      ∀ x, f x = x ↔ op (op o a) (op b x) = op (op a b) (op o x) := by
  let s : Steiner op := ⟨swap, cancel, dist⟩
  let f := turn op o a b
  have line (x : X) : op (turn op o b a x) (f x) = x := by
    apply Function.Involutive.injective (f := op o) (s.cancel o)
    apply Function.Involutive.injective (f := op (op a b)) (s.cancel _)
    unfold f
    rw [dist o, dist (op a b), turn_pair s o a b, swap a b,
      turn_pair s o b a, swap b a, swap b x, swap a x, swap (op a b)]
    exact pairing s o x a b
  have twice (x : X) : f (f x) = op x (f x) := by
    have e := line (f x)
    rw [show turn op o b a (f x) = x from undo_turn s o a b x] at e
    exact (cancel x (f (f x))).symm.trans (congrArg (op x) e)
  refine ⟨turn_base s _ _ _, twice, ?_, ?_⟩
  · intro x
    change f (f (f x)) = x
    rw [twice (f x), twice x, swap x (f x), cancel]
  · intro x
    change f x = x ↔ _
    rw [← turn_pair s o a b x]
    exact ((Function.Involutive.injective (f := op (op a b)) (cancel _)).eq_iff.trans
      (Function.Involutive.injective (f := op o) (cancel o)).eq_iff).symm

private lemma cycle_fix (s : Steiner op) {f : X → X} {o : X} (fo : f o = o)
    (pres : ∀ x y, f (op x y) = op (f x) (f y)) {u v w : X}
    (fu : f u = v) (fv : f v = w) (neq : u ≠ v) (eq : op u v = w) :
    op u (op o v) ≠ o ∧ f (op u (op o v)) = op u (op o v) := by
  constructor
  · intro e
    have e' := congrArg (op (op o v)) e
    rw [s.swap u (op o v), s.cancel, s.swap _ o, s.cancel] at e'
    exact neq e'
  · rw [pres, pres, fu, fv, fo, ← eq, s.dist v o, s.swap u v, s.cancel,
      s.swap v o, s.swap (op o v)]

private lemma cycle_in_subset (s : Steiner op) {f : X → X} {o : X} (fo : f o = o)
    (pres : ∀ x y, f (op x y) = op (f x) (f y)) (B : Set X) (ho : o ∈ B)
    (closed : ∀ u ∈ B, ∀ v ∈ B, op u v ∈ B) {a b c : X}
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (na : a ≠ o)
    (fa : f a = b) (fb : f b = c) (fc : f c = a) :
    ∃ z ∈ B, z ≠ o ∧ f z = z := by
  by_cases e : a = b
  · exact ⟨a, ha, na, fa.trans e.symm⟩
  let u := op (op a o) (op b c)
  let v := op (op a c) (op b o)
  let w := op (op a b) (op c o)
  have hu : u ∈ B := closed _ (closed _ ha _ ho) _ (closed _ hb _ hc)
  have hv : v ∈ B := closed _ (closed _ ha _ hc) _ (closed _ hb _ ho)
  have fu : f u = v := by
    unfold u v
    rw [pres, pres, pres, fa, fb, fc, fo, s.swap c a, s.swap (op b o)]
  have fv : f v = w := by
    unfold v w
    rw [pres, pres, pres, fa, fb, fc, fo, s.swap b a]
  have uv : op u v = w := pairing s a b c o
  by_cases eq : u = v
  · have fix : f u = u := fu.trans eq.symm
    by_cases zero : u = o
    · have wo : w = o := fv.symm.trans (by rw [← eq, fix, zero])
      have ab : op a b = c := by
        have m := congrArg (op (op c o)) wo
        unfold w at m
        rw [s.swap (op a b), s.cancel, s.swap _ o, s.swap c o, s.cancel] at m
        exact m
      exact ⟨_, closed _ ha _ (closed _ ho _ hb), cycle_fix s fo pres fa fb e ab⟩
    exact ⟨u, hu, zero, fix⟩
  exact ⟨_, closed _ hu _ (closed _ ho _ hv), cycle_fix s fo pres fu fv eq uv⟩

private lemma normalizer_step {P : Type} [Group P] [Finite P] (hp : IsPGroup 3 P)
    (H : Subgroup P) (h : H ≠ ⊤) :
    ∃ g ∈ Subgroup.normalizer H, g ∉ H ∧ g ^ 3 ∈ H := by
  have : Group.IsNilpotent P := hp.isNilpotent
  have lt : H < Subgroup.normalizer H :=
    Group.normalizerCondition_of_isNilpotent H (lt_top_iff_ne_top.mpr h)
  obtain ⟨g, gn, ng⟩ := IsConcreteLE.exists_of_lt lt
  obtain ⟨m, hm⟩ := hp g
  have step (k : ℕ) (hk : g ^ (3 ^ k) ∈ H) :
      ∃ u ∈ Subgroup.normalizer H, u ∉ H ∧ u ^ 3 ∈ H := by
    induction k with
    | zero => exact (ng (by simpa using hk)).elim
    | succ k ih =>
      by_cases a : g ^ (3 ^ k) ∈ H
      · exact ih a
      rw [pow_succ, pow_mul] at hk
      exact ⟨_, (Subgroup.normalizer (H : Set P)).pow_mem gn (3 ^ k), a, hk⟩
  exact step m (by rw [hm]; exact H.one_mem)

private lemma fixed_in {P : Type} [Group P] [Finite P] [MulAction P X]
    (hp : IsPGroup 3 P) (s : Steiner op)
    (pres : ∀ (g : P) (x y : X), g • op x y = op (g • x) (g • y))
    (o : X) (fixed : ∀ g : P, g • o = o) (U : Set X) (uo : o ∈ U)
    (act : ∀ (g : P) (x : X), x ∈ U → g • x ∈ U)
    (cu : ∀ x ∈ U, ∀ y ∈ U, op x y ∈ U) (nonempty : ∃ a ∈ U, a ≠ o) :
    ∃ z ∈ U, z ≠ o ∧ ∀ g : P, g • z = z := by
  classical
  let A := {a : X | a ∈ U ∧ a ≠ o}
  have fin : (MulAction.stabilizer P '' A).Finite := Set.toFinite _
  obtain ⟨a, ha, maximal⟩ := Set.Finite.exists_maximalFor' (MulAction.stabilizer P) A fin nonempty
  let H := MulAction.stabilizer P a
  refine ⟨a, ha.1, ha.2, ?_⟩
  suffices he : H = ⊤ from fun g => MulAction.mem_stabilizer_iff.mp
    (show g ∈ H by rw [he]; exact Subgroup.mem_top _)
  by_contra ne
  obtain ⟨g, gn, ng, cube⟩ := normalizer_step hp H ne
  let B := {x : X | x ∈ U ∧ ∀ u ∈ H, u • x = x}
  have keep {x : X} (m : x ∈ B) : g • x ∈ B := by
    refine ⟨act g x m.1, ?_⟩
    intro u hu
    have h := m.2 (g⁻¹ * u * g) ((Subgroup.mem_normalizer_iff''.mp gn u).mp hu)
    simpa [mul_smul] using congrArg (fun y : X => g • y) h
  have base : a ∈ B := ⟨ha.1, fun _ h => h⟩
  have closed : ∀ x ∈ B, ∀ y ∈ B, op x y ∈ B := by
    intro x hx y hy
    refine ⟨cu _ hx.1 _ hy.1, ?_⟩
    intro u hu
    rw [pres, hx.2 u hu, hy.2 u hu]
  have back : g • (g • (g • a)) = a := by
    simpa [pow_succ, mul_smul] using (show g ^ 3 • a = a from cube)
  obtain ⟨z, hz, nz, fz⟩ := cycle_in_subset s (f := fun x => g • x) (fixed g) (pres g) B
    ⟨uo, fun u _ => fixed u⟩ closed base (keep base) (keep (keep base)) ha.2 rfl rfl back
  have le : H ≤ MulAction.stabilizer P z := fun u hu => hz.2 u hu
  exact ng (maximal (show z ∈ A from ⟨hz.1, nz⟩) le (show g ∈ MulAction.stabilizer P z from fz))

/- A finite 3-group acting by automorphisms on a nontrivial distributive Steiner
quasigroup cannot have just one fixed point. -/
private theorem secondFixedPoint {P : Type} [Group P] [Finite P] [MulAction P X]
    (hp : IsPGroup 3 P) (swap : ∀ u v, op u v = op v u) (cancel : ∀ u v, op u (op u v) = v)
    (dist : ∀ u v w, op u (op v w) = op (op u v) (op u w))
    (pres : ∀ (g : P) (x y : X), g • op x y = op (g • x) (g • y))
    (o : X) (fixed : ∀ g : P, g • o = o) (nonempty : ∃ a, a ≠ o) :
    ∃ z : X, z ≠ o ∧ ∀ g : P, g • z = z := by
  obtain ⟨a, ha⟩ := nonempty
  obtain ⟨z, _, nz, hz⟩ := fixed_in hp ⟨swap, cancel, dist⟩ pres o fixed Set.univ
    (Set.mem_univ _) (fun _ _ _ => Set.mem_univ _) (fun _ _ _ _ => Set.mem_univ _)
    ⟨a, Set.mem_univ _, ha⟩
  exact ⟨z, nz, hz⟩

/- The permutation group generated by squares of triples of point reflections based at `o`. -/
public def triangleGroup (op : X → X → X) (o : X) (S : Set X) : Subgroup (Equiv.Perm X) :=
  Subgroup.closure {g | ∃ a ∈ S, ∃ b ∈ S, ∀ x, g x = turn op o a b x}

open scoped IsMulCommutative in
private lemma nilpotent_cubes (P : Type) [Group P] [Group.IsNilpotent P] :
    ∀ T : Set P, T.Finite → Subgroup.closure T = ⊤ → (∀ t ∈ T, t ^ 3 = 1) →
      Finite P ∧ IsPGroup 3 P := by
  refine Group.nilpotent_center_quotient_ind
    (P := fun G _ _ => ∀ T : Set G, T.Finite → Subgroup.closure T = ⊤ →
      (∀ t ∈ T, t ^ 3 = 1) → Finite G ∧ IsPGroup 3 G) P ?_ ?_
  · intro G _ _ _ _ _ _
    exact ⟨inferInstance, IsPGroup.of_subsingleton _ _⟩
  · intro P _ _ ih T ft gen cube
    let Z := Subgroup.center P
    let q := QuotientGroup.mk' Z
    have onto : Subgroup.closure (q '' T) = ⊤ := by
      rw [← MonoidHom.map_closure, gen, Subgroup.map_top_of_surjective _
        (QuotientGroup.mk'_surjective Z)]
    obtain ⟨fQ, pq⟩ := ih _ (ft.image q) onto (by
      rintro _ ⟨t, ht, rfl⟩
      rw [← map_pow, cube _ ht, map_one])
    have : Z.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr fQ
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp pq
    have index : Z.index = 3 ^ k := Z.index_eq_card.trans hk
    let v := MonoidHom.transferCenterPow P
    have bound (g : P) : g ^ (3 ^ (k + 1)) = 1 := by
      have m : g ∈ Subgroup.closure T := by rw [gen]; exact Subgroup.mem_top _
      have ev : v g ^ 3 = 1 := by
        induction m using Subgroup.closure_induction with
        | mem t ht => rw [← map_pow, cube _ ht, map_one]
        | one => rw [map_one, one_pow]
        | mul a b _ _ ia ib => rw [map_mul, mul_pow, ia, ib, one_mul]
        | inv a _ ia => rw [map_inv, inv_pow, ia, inv_one]
      rw [pow_succ, ← index, pow_mul]
      exact congrArg (fun u : Z => u.val) ev
    have : Group.FG P := Group.fg_iff.mpr ⟨T, gen, ft⟩
    have : Group.FG Z := Z.fg_of_index_ne_zero
    have d := card_dvd_exponent_pow_rank' Z (n := 3 ^ (k + 1)) (fun z =>
      Subtype.ext (by rw [Subgroup.coe_pow, bound, Subgroup.coe_one]))
    have : Finite Z := Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero
      (pow_ne_zero _ (pow_ne_zero _ (by decide : (3 : ℕ) ≠ 0))) d)
    exact ⟨Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := Z)).symm,
      fun g => ⟨k + 1, bound g⟩⟩

/- On a nontrivial distributive Steiner quasigroup, nilpotence of the triangle group
for finitely many parameters gives a second point associating with every parameter pair. -/
public theorem triangleFixedPoint (swap : ∀ u v, op u v = op v u)
    (cancel : ∀ u v, op u (op u v) = v)
    (dist : ∀ u v w, op u (op v w) = op (op u v) (op u w))
    (o : X) (S : Set X) (hf : S.Finite) (ht : Group.IsNilpotent (triangleGroup op o S))
    (nonempty : ∃ a, a ≠ o) :
    ∃ z : X, z ≠ o ∧ ∀ a ∈ S, ∀ b ∈ S, op (op o a) (op b z) = op (op a b) (op o z) := by
  let H := triangleGroup op o S
  have s : Steiner op := ⟨swap, cancel, dist⟩
  let T := {p : Equiv.Perm X | ∃ a ∈ S, ∃ b ∈ S, ∀ x, p x = turn op o a b x}
  let perm (a b : X) : Equiv.Perm X := {
    toFun := turn op o a b
    invFun := turn op o b a
    left_inv := undo_turn s o a b
    right_inv := undo_turn s o b a }
  have ft : T.Finite := by
    apply (hf.image2 perm hf).subset
    rintro g ⟨a, ha, b, hb, h⟩
    exact ⟨a, ha, b, hb, Equiv.ext fun x => (h x).symm⟩
  obtain ⟨fH, pH⟩ := @nilpotent_cubes H _ ht (H.subtype ⁻¹' T)
    (ft.preimage H.subtype_injective.injOn) (Subgroup.closure_preimage_eq_top T) (by
      rintro g ⟨a, ha, b, hb, h⟩
      apply Subtype.ext
      rw [Subgroup.coe_pow]
      change g.val ^ 3 = 1
      apply Equiv.ext
      intro x
      change ∀ x, g.val x = turn op o a b x at h
      change (g.val ^ 3) x = x
      rw [pow_succ, pow_two, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h, h, h]
      exact (triangleAction swap cancel dist o a b).2.2.1 x)
  have action (g : Equiv.Perm X) (hg : g ∈ H) :
      g o = o ∧ ∀ u v, g (op u v) = op (g u) (g v) := by
    unfold H triangleGroup at hg
    induction hg using Subgroup.closure_induction with
    | mem g h =>
      obtain ⟨a, _, b, _, h⟩ := h
      exact ⟨(h o).trans (turn_base s o a b), fun u v => by
        rw [h, h, h]; exact turn_preserves s o a b u v⟩
    | one => exact ⟨rfl, fun _ _ => rfl⟩
    | mul g k _ _ ag ak =>
      simp only [Equiv.Perm.mul_apply, ak.1, ag.1, ak.2, ag.2, implies_true, and_self]
    | inv g _ ag =>
      constructor
      · apply g.injective
        simp [ag.1]
      · intro u v
        apply g.injective
        rw [ag.2]
        simp
  obtain ⟨z, hz, fix⟩ := secondFixedPoint (P := H) pH swap cancel dist
    (fun g => (action _ g.property).2) o (fun g => (action _ g.property).1) nonempty
  refine ⟨z, hz, ?_⟩
  intro a ha b hb
  let g : Equiv.Perm X := {
    toFun := turn op o a b
    invFun := turn op o b a
    left_inv := undo_turn s o a b
    right_inv := undo_turn s o b a }
  have m : g ∈ H := Subgroup.subset_closure (k := {p : Equiv.Perm X |
    ∃ a ∈ S, ∃ b ∈ S, ∀ x, p x = turn op o a b x}) ⟨a, ha, b, hb, fun _ => rfl⟩
  exact ((triangleAction swap cancel dist o a b).2.2.2 z).mp (fix ⟨g, m⟩)

namespace Steiner

private def mirror (s : Steiner op) (x : X) : Equiv.Perm X :=
  ⟨op x, op x, s.cancel x, s.cancel x⟩

private def L (s : Steiner op) (o a : X) := s.mirror o * s.mirror a

private def P (s : Steiner op) (o a b : X) : Equiv.Perm X :=
  ⟨turn op o a b, turn op o b a, undo_turn s o a b, undo_turn s o b a⟩

private lemma idem (s : Steiner op) (x : X) : op x x = x := by
  apply Function.Involutive.injective (f := op (op x x)) (s.cancel (op x x))
  rw [← s.dist x x x, s.swap (op x x) x]

private lemma L_apply (s : Steiner op) (o a x : X) : s.L o a x = op o (op a x) := rfl

private lemma L_origin (s : Steiner op) (o : X) : s.L o o = 1 :=
  Equiv.ext (s.cancel o)

private lemma L_eval (s : Steiner op) (o a : X) : s.L o a o = a := by
  rw [s.L_apply, s.swap a o, s.cancel]

private lemma L_star (s : Steiner op) (o a b : X) :
    s.L o (op a b) = s.L o a * (s.L o b)⁻¹ * s.L o a := by
  apply Equiv.ext
  intro x
  change op o (op (op a b) x) = op o (op a (op b (op o (op o (op a x)))))
  rw [s.cancel o, conjugate s]

private lemma L_plus (s : Steiner op) (o a b : X) :
    s.L o (op o (op a b)) = (s.L o a)⁻¹ * s.L o b * (s.L o a)⁻¹ := by
  rw [s.L_star o o, s.L_origin, one_mul, mul_one, s.L_star, mul_inv_rev, mul_inv_rev,
    inv_inv, mul_assoc]

private lemma L_cube (s : Steiner op) (o a : X) : s.L o a ^ 3 = 1 := by
  apply Equiv.ext
  intro x
  rw [pow_succ, pow_two]
  change op o (op a (op o (op a (op o (op a x))))) = x
  rw [← conjugate s a o x, s.swap a o, conjugate s o a, s.cancel, s.cancel, s.cancel]

private lemma P_form (s : Steiner op) (o a b : X) :
    s.P o a b = s.L o a * (s.L o b)⁻¹ * (s.L o a)⁻¹ * s.L o b := by
  apply Equiv.ext
  intro x
  change turn op o a b x = op o (op a (op b (op o (op a (op o (op o (op b x)))))))
  rw [s.cancel]; rfl

private lemma compatible (s : Steiner op) (o a b : X) :
    s.P o a b = 1 ↔ Commute (s.L o a) (s.L o b) := by
  rw [s.P_form, mul_eq_one_iff_eq_inv, mul_inv_eq_iff_eq_mul]
  constructor
  · intro h
    have c : Commute (s.L o a) (s.L o b)⁻¹ := h
    simpa using c.inv_right
  · exact fun h => h.inv_right.eq

private lemma switch (s : Steiner op) {o a b c : X} (h : s.P o a b c = c) :
    s.P o b a c = c := by
  change (s.P o a b)⁻¹ c = c
  apply (s.P o a b).injective
  simp [h]

private lemma reflect (s : Steiner op) {o a b c : X} (h : s.P o a b c = c) :
    s.P o c b a = a := by
  have q := ((triangleAction s.swap s.cancel s.dist o a b).2.2.2 c).mp h
  apply ((triangleAction s.swap s.cancel s.dist o c b).2.2.2 a).mpr
  rw [s.swap b a, s.swap c b, s.swap (op o c), s.swap (op b c)]
  exact q.symm

private lemma last_two (s : Steiner op) {o a b c : X} (h : s.P o a b c = c) :
    s.P o a c b = b := s.switch (s.reflect (s.switch h))

private lemma L_covariant (s : Steiner op) (o : X) (f : Equiv.Perm X) (fo : f o = o)
    (fp : ∀ x y, f (op x y) = op (f x) (f y)) (a : X) :
    s.L o (f a) = f * s.L o a * f⁻¹ := by
  apply Equiv.ext
  intro x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, s.L_apply, s.L_apply, fp, fp, fo]
  simp

private lemma P_covariant (s : Steiner op) (o : X) (f : Equiv.Perm X) (fo : f o = o)
    (fp : ∀ x y, f (op x y) = op (f x) (f y)) (a b : X) :
    s.P o (f a) (f b) = f * s.P o a b * f⁻¹ := by
  rw [s.P_form, s.P_form, s.L_covariant o f fo fp, s.L_covariant o f fo fp]
  group

private lemma member (s : Steiner op) (o : X) {Y : Set X} {a b : X} (ha : a ∈ Y) (hb : b ∈ Y) :
    s.P o a b ∈ triangleGroup op o Y := by
  unfold triangleGroup
  exact Subgroup.subset_closure ⟨a, ha, b, hb, fun _ => rfl⟩

private lemma P_pres (s : Steiner op) (o a b x y : X) :
    s.P o a b (op x y) = op (s.P o a b x) (s.P o a b y) := turn_preserves s _ _ _ _ _

private lemma P_origin (s : Steiner op) (o a b : X) : s.P o a b o = o := turn_base s _ _ _

private def Closed (op : X → X → X) (Y : Set X) : Prop := ∀ a ∈ Y, ∀ b ∈ Y, op a b ∈ Y

private lemma P_mem (s : Steiner op) {Y : Set X} (cl : Closed op Y) {o a b x : X}
    (ho : o ∈ Y) (ha : a ∈ Y) (hb : b ∈ Y) (hx : x ∈ Y) : s.P o a b x ∈ Y :=
  cl _ ho _ (cl _ ha _ (cl _ hb _ (cl _ ho _ (cl _ ha _ (cl _ hb _ hx)))))

private lemma fixed_subset (s : Steiner op) (o : X) (Y : Set X)
    (fin : Finite (triangleGroup op o Y)) (pg : IsPGroup 3 (triangleGroup op o Y))
    (W : Set X) (wo : o ∈ W) (cw : Closed op W) (we : ∃ x ∈ W, x ≠ o)
    (stable : ∀ a ∈ Y, ∀ b ∈ Y, ∀ z ∈ W, s.P o a b z ∈ W) :
    ∃ z ∈ W, z ≠ o ∧ ∀ a ∈ Y, ∀ b ∈ Y, s.P o a b z = z := by
  let H := triangleGroup op o Y
  have acts (f : Equiv.Perm X) (hf : f ∈ H) : f o = o ∧
      (∀ u v, f (op u v) = op (f u) (f v)) ∧ ∀ z, f z ∈ W ↔ z ∈ W := by
    unfold H triangleGroup at hf
    induction hf using Subgroup.closure_induction with
    | mem f h =>
      obtain ⟨a, ha, b, hb, h⟩ := h
      have eq : f = s.P o a b := Equiv.ext h
      subst f
      refine ⟨s.P_origin _ _ _, s.P_pres _ _ _, fun z => ⟨fun m => ?_, stable _ ha _ hb z⟩⟩
      have e := stable _ hb _ ha _ m
      change turn op o b a (turn op o a b z) ∈ W at e
      rwa [undo_turn s] at e
    | one => exact ⟨rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩
    | mul a b _ _ ia ib =>
      exact ⟨by rw [Equiv.Perm.mul_apply, ib.1, ia.1], fun x y => by
        simp only [Equiv.Perm.mul_apply, ib.2.1, ia.2.1], fun z =>
          (ia.2.2 (b z)).trans (ib.2.2 z)⟩
    | inv a _ ia =>
      refine ⟨?_, ?_, fun z => ?_⟩
      · apply a.injective; simp [ia.1]
      · intro x y
        apply a.injective
        rw [ia.2.1]; simp
      · simpa using (ia.2.2 (a⁻¹ z)).symm
  obtain ⟨z, wz, ne, fix⟩ := fixed_in (P := H) pg s (fun g => (acts _ g.property).2.1)
    o (fun g => (acts _ g.property).1) W wo
    (fun g x => ((acts _ g.property).2.2 x).mpr) cw we
  exact ⟨z, wz, ne, fun a ha b hb => fix ⟨_, s.member o ha hb⟩⟩

private lemma shift_commutator {G : Type} [Group G] {r u : G} (ru : Commute r u) (h : G) :
    r⁻¹ * h * r⁻¹ * u⁻¹ * (r⁻¹ * h * r⁻¹)⁻¹ * u = r⁻¹ * (h * u⁻¹ * h⁻¹ * u) * r := by
  calc
    _ = r⁻¹ * h * (r⁻¹ * u⁻¹ * r) * h⁻¹ * (r * u) := by group
    _ = _ := by rw [ru.inv_left.inv_right.eq, mul_assoc u⁻¹, inv_mul_cancel, mul_one, ru.eq]; group

private lemma shift (s : Steiner op) {o r h u : X}
    (ru : Commute (s.L o r) (s.L o u)) (fix : s.P o h u r = r) :
    s.P o (op o (op r h)) u = s.P o h u := by
  have e := s.L_covariant o _ (s.P_origin o h u) (s.P_pres o h u) r
  rw [fix] at e
  have c : Commute (s.P o h u) (s.L o r) := mul_inv_eq_iff_eq_mul.mp e.symm
  rw [s.P_form, s.L_plus, shift_commutator ru, ← s.P_form, c.symm.inv_left.eq,
    mul_assoc, inv_mul_cancel, mul_one]

private lemma fixed_set_eq (s : Steiner op) {o a b k u : X}
    (au : s.P o k u a = a) (bu : s.P o k u b = b) (fu : s.P o a b u = u) :
    s.P o (s.P o a b k) u = s.P o k u := by
  have q := s.P_covariant o _ (s.P_origin o k u) (s.P_pres o k u) a b
  rw [au, bu] at q
  have com : Commute (s.P o k u) (s.P o a b) := mul_inv_eq_iff_eq_mul.mp q.symm
  have e := s.P_covariant o _ (s.P_origin o a b) (s.P_pres o a b) k u
  rw [fu, com.symm.eq, mul_inv_cancel_right] at e
  exact e

private lemma central_point (s : Steiner op) {o p : X} {Y : Set X}
    (yo : o ∈ Y) (cl : Closed op Y) (fy : Y.Finite)
    (fin : Finite (triangleGroup op o Y)) (pg : IsPGroup 3 (triangleGroup op o Y))
    (ne : ∃ z, z ≠ o)
    (gen : ∀ f : Equiv.Perm X, (∀ x y, f (op x y) = op (f x) (f y)) →
      (∀ y ∈ Y, f y = y) → f p = p → f = 1) :
    ∃ z, z ≠ o ∧ (∀ y ∈ Y, Commute (s.L o z) (s.L o y)) ∧ Commute (s.L o z) (s.L o p) := by
  classical
  let F := {u | u ≠ o ∧ ∀ a ∈ Y, ∀ b ∈ Y, s.P o a b u = u}
  let R (u : X) := {k | k ∈ Y ∧ Commute (s.L o u) (s.L o k)}
  have nonempty : F.Nonempty := by
    obtain ⟨x, nx⟩ := ne
    obtain ⟨z, _, nz, fz⟩ := s.fixed_subset o Y fin pg Set.univ (Set.mem_univ _)
      (fun _ _ _ _ => Set.mem_univ _) ⟨x, Set.mem_univ _, nx⟩ (fun _ _ _ _ _ _ => Set.mem_univ _)
    exact ⟨z, nz, fz⟩
  have fr : (R '' F).Finite := fy.powerset.subset (by
    rintro _ ⟨u, _, rfl⟩
    exact fun _ h => h.1)
  obtain ⟨u, hu, maximal⟩ := Set.Finite.exists_maximalFor' R F fr nonempty
  have uy (k : X) (hk : k ∈ Y) (t : X) (ht : t ∈ Y) : s.P o k u t = t :=
    s.last_two (hu.2 k hk t ht)
  have all (h : X) (hh : h ∈ Y) : Commute (s.L o u) (s.L o h) := by
    by_contra bad
    have moved : s.P o h u p ≠ p := fun e => bad ((s.compatible o h u).mp
      (gen _ (s.P_pres _ _ _) (uy h hh) e)).symm
    let w := op p (op o (s.P o h u p))
    have nw : w ≠ o := by
      intro e
      have d := congrArg (op p) e
      unfold w at d
      rw [s.cancel, s.swap p o] at d
      exact moved ((s.mirror o).injective d)
    let A := {k | k ∈ Y ∧ s.P o k u = s.P o h u}
    let W := {z | ∀ k ∈ A, Commute (s.L o z) (s.L o k)}
    have wo : o ∈ W := by
      intro k _
      rw [s.L_origin]
      exact Commute.one_left _
    have cw : Closed op W := by
      intro a ha b hb k hk
      rw [s.L_star]
      exact ((ha k hk).mul_left (hb k hk).inv_left).mul_left (ha k hk)
    have ww : w ∈ W := by
      intro k hk
      apply Commute.symm
      apply (s.compatible _ _ _).mp
      apply gen _ (s.P_pres _ _ _)
      · intro t ht
        apply s.last_two
        unfold w
        rw [← hk.2]
        exact displacementPreserved s.swap s.cancel s.dist o k u t p (uy k hk.1 t ht)
      · apply s.last_two
        unfold w
        rw [← hk.2]
        exact displacementFixed s.swap s.cancel s.dist o k u p
    have stable (a : X) (ha : a ∈ Y) (b : X) (hb : b ∈ Y) (z : X) (hz : z ∈ W) :
        s.P o a b z ∈ W := by
      intro k hk
      have m : s.P o b a k ∈ A :=
        ⟨s.P_mem cl yo hb ha hk.1, (s.fixed_set_eq (uy k hk.1 b hb) (uy k hk.1 a ha)
          (hu.2 b hb a ha)).trans hk.2⟩
      have C := (hz _ m).map (MulAut.conj (s.P o a b))
      rw [MulAut.conj_apply, MulAut.conj_apply,
        ← s.L_covariant o _ (s.P_origin _ _ _) (s.P_pres _ _ _),
        ← s.L_covariant o _ (s.P_origin _ _ _) (s.P_pres _ _ _),
        show s.P o a b (s.P o b a k) = k from undo_turn s o b a k] at C
      exact C
    obtain ⟨z, wz, nz, fz⟩ := s.fixed_subset o Y fin pg W wo cw ⟨w, ww, nw⟩ stable
    have zh : Commute (s.L o z) (s.L o h) := wz h ⟨hh, rfl⟩
    have le : R u ⊆ R z := by
      rintro r ⟨hr, cr⟩
      have k : op o (op h r) ∈ A := by
        rw [s.swap h r]
        exact ⟨cl _ yo _ (cl _ hr _ hh), s.shift cr.symm (uy h hh r hr)⟩
      have t := wz _ k
      rw [s.L_plus] at t
      have e := (zh.mul_right t).mul_right zh
      exact ⟨hr, by simpa [mul_assoc] using e⟩
    exact bad ((maximal (show z ∈ F from ⟨nz, fz⟩) le) (show h ∈ R z from ⟨hh, zh⟩)).2
  refine ⟨u, hu.1, all, (s.compatible _ _ _).mp ?_⟩
  apply gen _ (s.P_pres _ _ _)
  · intro y hy
    apply s.last_two
    rw [(s.compatible _ _ _).mpr (all y hy)]
    rfl
  apply s.reflect
  rw [(s.compatible _ _ _).mpr (Commute.refl _)]
  rfl

open Subgroup
open scoped commutatorElement

private lemma on_generators {G Q : Type} [Group G] [Group Q] {S : Set G}
    (h : closure S = ⊤) (f : G →* Q) (x : Q)
    (hs : ∀ s ∈ S, Commute x (f s)) : ∀ g, Commute x (f g) := by
  intro g
  have hm : g ∈ closure S := by rw [h]; exact mem_top _
  induction hm using closure_induction with
  | mem a ha => exact hs a ha
  | one => rw [map_one]; exact Commute.one_right _
  | mul a b _ _ ha hb => rw [map_mul]; exact ha.mul_right hb
  | inv a _ ha => rw [map_inv]; exact ha.inv_right

private lemma by_centerless {G : Type} [Group G] (T : Set G) (ft : T.Finite)
    (gen : closure T = ⊤) (test : ∀ (Q : Type) [Group Q] (q : G →* Q),
      Function.Surjective q → (∀ z : Q, (∀ y : Q, Commute z y) → z = 1) → ∀ t ∈ T, q t = 1) :
    Group.IsNilpotent G := by
  classical
  let Z := upperCentralSeries G
  let C := ⨆ n : ℕ, Z n
  have mono : Monotone Z := Subgroup.upperCentralSeries_mono G
  have bound (f : G → G) (h : ∀ t ∈ T, f t ∈ C) : ∃ n : ℕ, ∀ t ∈ T, f t ∈ Z n := by
    choose m hm using fun t : T => (mem_iSup_of_directed mono.directed_le).mp (h t t.property)
    have : Finite T := ft
    obtain ⟨n, hn⟩ := (Set.finite_range m).bddAbove
    exact ⟨n, fun t ht => mono (hn (Set.mem_range_self (f := m) (⟨t, ht⟩ : T))) (hm ⟨t, ht⟩)⟩
  have mod_iff (A : Subgroup G) [A.Normal] (a b : G) :
      ⁅a, b⁆ ∈ A ↔ Commute (QuotientGroup.mk' A a) (QuotientGroup.mk' A b) := by
    rw [← QuotientGroup.eq_one_iff, commutatorElement_def]
    change QuotientGroup.mk' A _ = 1 ↔ _
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
    rfl
  let q := QuotientGroup.mk' C
  have cen (z : G ⧸ C) (h : ∀ y, Commute z y) : z = 1 := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective C z
    obtain ⟨n, hn⟩ := bound (fun y => ⁅x, y⁆) (fun y _ => (mod_iff C x y).mpr (h (q y)))
    have step : x ∈ Z (n+1) := by
      apply mem_upperCentralSeries_succ_iff.mpr
      intro y
      apply (mod_iff (Z n) x y).mpr
      exact on_generators gen (QuotientGroup.mk' (Z n)) _
        (fun t ht => (mod_iff (Z n) x t).mp (hn t ht)) y
    exact (QuotientGroup.eq_one_iff _).mpr ((le_iSup Z (n+1)) step)
  have tot := test _ q (QuotientGroup.mk'_surjective C) cen
  obtain ⟨n, hn⟩ := bound id (fun t ht => (QuotientGroup.eq_one_iff _).mp (tot t ht))
  exact ⟨n, top_unique (by rw [← gen]; exact (closure_le _).mpr (fun t ht => hn t ht))⟩

private def translations (s : Steiner op) (o : X) (S : Set X) : Subgroup (Equiv.Perm X) :=
  closure (s.L o '' S)

private lemma translations_three (s : Steiner op) (o : X) (S : Set X) (hf : S.Finite)
    (hn : Group.IsNilpotent (s.translations o S)) :
    Finite (s.translations o S) ∧ IsPGroup 3 (s.translations o S) := by
  let H := s.translations o S
  apply @nilpotent_cubes H _ hn (H.subtype ⁻¹' (s.L o '' S))
    ((hf.image _).preimage H.subtype_injective.injOn) (closure_preimage_eq_top _)
  rintro g ⟨x, _, hx⟩
  apply Subtype.ext
  change s.L o x = g.val at hx
  rw [Subgroup.coe_pow, ← hx]
  exact s.L_cube o x

private lemma subgroup_triangles (s : Steiner op) (o : X) {S : Set X}
    (H : Subgroup (Equiv.Perm X)) (mem : ∀ a ∈ S, s.L o a ∈ H) :
    triangleGroup op o S ≤ H := by
  apply (closure_le _).mpr
  rintro g ⟨a, ha, b, hb, eq⟩
  have e : g = s.P o a b := Equiv.ext eq
  rw [e, s.P_form]
  exact H.mul_mem (H.mul_mem (H.mul_mem (mem _ ha) (H.inv_mem (mem _ hb)))
    (H.inv_mem (mem _ ha))) (mem _ hb)

private lemma adjoin_point (s : Steiner op) (o p : X) (S : Set X) (hf : S.Finite)
    (hn : Group.IsNilpotent (s.translations o S)) (ne : ∃ z, z ≠ o)
    (gen : ∀ f : Equiv.Perm X, (∀ x y, f (op x y) = op (f x) (f y)) →
      f o = o → (∀ y ∈ insert p S, f y = y) → f = 1) :
    ∃ z, z ≠ o ∧ ∀ y ∈ insert p S, Commute (s.L o z) (s.L o y) := by
  let H := s.translations o S
  obtain ⟨fin, pg⟩ := s.translations_three o S hf hn
  let Y := {x | s.L o x ∈ H}
  have sub : S ⊆ Y := fun x hx => subset_closure (Set.mem_image_of_mem _ hx)
  have yo : o ∈ Y := by
    change s.L o o ∈ H
    rw [s.L_origin]; exact H.one_mem
  have fy : Y.Finite := by
    apply (Set.finite_range (fun g : H => g.val o)).subset
    intro x hx
    exact ⟨⟨_, hx⟩, s.L_eval o x⟩
  have cl : Closed op Y := by
    intro a ha b hb
    change s.L o (op a b) ∈ H
    rw [s.L_star]
    exact H.mul_mem (H.mul_mem ha (H.inv_mem hb)) ha
  have le := s.subgroup_triangles o (S := Y) H (fun _ m => m)
  have fi := Finite.of_injective (Subgroup.inclusion le) (Subgroup.inclusion_injective le)
  obtain ⟨z, nz, common, extra⟩ := s.central_point (p := p) yo cl fy fi (pg.to_le le) ne
    (fun f pres hY hp => gen f pres (hY _ yo) fun x hx => by
      rcases hx with rfl | h
      · exact hp
      · exact hY x (sub h))
  refine ⟨z, nz, ?_⟩
  rintro x (rfl | h)
  · exact extra
  · exact common _ (sub h)

private def sandwich {Q : Type} [Group Q] (a b : Q) := a * b⁻¹ * a

private def span {Q : Type} [Group Q] (S : Set Q) :=
  {x | ∀ W : Set Q, 1 ∈ W → S ⊆ W → Closed sandwich W → x ∈ W}

private lemma in_span {Q : Type} [Group Q] {S : Set Q} : S ⊆ span S :=
  fun _ hx _ _ sub _ => sub hx

private lemma one_span {Q : Type} [Group Q] (S : Set Q) : (1 : Q) ∈ span S :=
  fun _ ho _ _ => ho

private lemma span_closed {Q : Type} [Group Q] (S : Set Q) : Closed sandwich (span S) :=
  fun _ ha _ hb W ho sub cl => cl _ (ha W ho sub cl) _ (hb W ho sub cl)

private lemma central_image {Q : Type} [Group Q] (f : X → Q) (o : X) (s : Steiner op)
    (fo : f o = 1) (pres : ∀ a b, f (op a b) = sandwich (f a) (f b))
    (S : Set X) (gen : closure (f '' S) = ⊤)
    (cen : ∀ z : Q, (∀ y : Q, Commute z y) → z = 1) (z : X)
    (h : ∀ y ∈ S, Commute (s.L o z) (s.L o y)) : f z = 1 := by
  have all (x : Q) (hx : ∀ y ∈ S, Commute x (f y)) : x = 1 := by
    apply cen
    apply on_generators gen (MonoidHom.id Q) x
    rintro _ ⟨y, hy, rfl⟩
    exact hx y hy
  have Lf (a t : X) : f (s.L o a t) = (f a)⁻¹ * f t * (f a)⁻¹ := by
    rw [s.L_apply, pres, pres, fo]
    simp [sandwich, mul_assoc]
  apply all
  intro y hy
  let A := (f z)⁻¹ * (f y)⁻¹
  let B := (f y)⁻¹ * (f z)⁻¹
  have swap (t : X) : A * f t * B = B * f t * A := by
    have q := congrArg f (DFunLike.congr_fun (h y hy).eq t)
    simp only [Equiv.Perm.mul_apply, Lf] at q
    simpa only [A, B, mul_assoc] using q
  have ab : A * B = B * A := by simpa [fo] using swap o
  have e : B⁻¹ * A = 1 := by
    apply all
    intro t _
    apply mul_right_cancel (b := B)
    calc
      _ = B⁻¹ * (A * f t * B) := by group
      _ = B⁻¹ * (B * f t * A) := by rw [swap]
      _ = f t * (B⁻¹ * A) * B := by rw [mul_assoc (f t), mul_assoc B⁻¹ A, ab]; group
  have c : Commute (f y)⁻¹ (f z)⁻¹ := inv_mul_eq_one.mp e
  simpa using c.inv_left.inv_right.symm

private lemma span_commutes (s : Steiner op) (o : X) {S : Set X} {Q : Type} [Group Q]
    (q : s.translations o S →* Q) (a b : Q)
    (ha : a ∈ span (q '' ((s.translations o S).subtype ⁻¹' (s.L o '' S))))
    (hb : b ∈ span (q '' ((s.translations o S).subtype ⁻¹' (s.L o '' S)))) :
    sandwich a b = sandwich b a := by
  let H := s.translations o S
  let W := {z : Q | ∃ g : H, q g = z ∧ ∃ x : X, g.val = s.L o x}
  have one : 1 ∈ W := ⟨1, map_one q, o, (s.L_origin o).symm⟩
  have sub : q '' (H.subtype ⁻¹' (s.L o '' S)) ⊆ W := by
    rintro _ ⟨g, ⟨x, _, hx⟩, rfl⟩
    exact ⟨g, rfl, x, hx.symm⟩
  have prod (g k : H) (x y : X) (gx : g.val = s.L o x) (ky : k.val = s.L o y) :
      (g * k⁻¹ * g).val = s.L o (op x y) := by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, gx, ky, s.L_star]
  have closed : Closed sandwich W := by
    rintro _ ⟨g, rfl, x, gx⟩ _ ⟨k, rfl, y, ky⟩
    exact ⟨g * k⁻¹ * g, by simp [sandwich], op x y, prod g k x y gx ky⟩
  obtain ⟨g, rfl, x, gx⟩ := ha W one sub closed
  obtain ⟨k, rfl, y, ky⟩ := hb W one sub closed
  have eq : g * k⁻¹ * g = k * g⁻¹ * k :=
    Subtype.ext (by rw [prod g k x y gx ky, prod k g y x ky gx, s.swap])
  simpa [sandwich] using congrArg q eq

private lemma by_span {Q : Type} [Group Q] {ι : Type} (f : ι → Q) (p : ι) (T : Set ι)
    (ft : T.Finite) (gen : closure (f '' insert p T) = ⊤)
    (cen : ∀ z : Q, (∀ y : Q, Commute z y) → z = 1)
    (sym : ∀ a ∈ span (f '' insert p T), ∀ b ∈ span (f '' insert p T),
      sandwich a b = sandwich b a)
    (ih : ∀ (Z : Type) (mul : Z → Z → Z) (r : Steiner mul) (w : Z) (u : ι → Z),
      Group.IsNilpotent (r.translations w (u '' T))) : ∀ y ∈ f '' insert p T, y = 1 := by
  classical
  let B := f '' insert p T
  let Z := span B
  let w : Z := ⟨1, one_span B⟩
  let mul (a b : Z) : Z := ⟨sandwich a.val b.val, span_closed B _ a.property _ b.property⟩
  have r : Steiner mul := by
    constructor
    · intro a b
      exact Subtype.ext (sym a a.property b b.property)
    · intro a b
      apply Subtype.ext
      change sandwich a.val (sandwich a.val b.val) = b.val
      simp [sandwich, mul_assoc]
    · intro a b c
      apply Subtype.ext
      change sandwich a.val (sandwich b.val c.val) =
        sandwich (sandwich a.val b.val) (sandwich a.val c.val)
      simp [sandwich, mul_assoc]
  let u (i : ι) : Z := if hi : i ∈ insert p T then
      ⟨f i, in_span (Set.mem_image_of_mem _ hi)⟩ else w
  have ui (i : ι) (hi : i ∈ insert p T) : (u i).val = f i := by simp only [u, dite_eq_left hi]
  have beq : Subtype.val '' (insert (u p) (u '' T)) = B := by
    rw [← Set.image_insert_eq, Set.image_image]
    exact Set.image_congr fun i hi => ui i hi
  have span_gen (g : Equiv.Perm Z) (pres : ∀ a b, g (mul a b) = mul (g a) (g b))
      (gw : g w = w) (fix : ∀ z ∈ insert (u p) (u '' T), g z = z) : g = 1 := by
    let W := {a : Q | ∃ z : Z, z.val = a ∧ g z = z}
    have sub : B ⊆ W := by
      rw [← beq]
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, rfl, fix z hz⟩
    have cl : Closed sandwich W := by
      rintro _ ⟨a, rfl, ha⟩ _ ⟨b, rfl, hb⟩
      exact ⟨mul a b, rfl, by rw [pres, ha, hb]⟩
    apply Equiv.ext
    intro z
    obtain ⟨v, ev, gv⟩ := z.property W ⟨w, rfl, gw⟩ sub cl
    change g z = z
    rwa [← (show v = z from Subtype.ext ev)]
  intro y hy
  by_contra ny
  obtain ⟨z, nz, common⟩ := r.adjoin_point w (u p) _ (ft.image u) (ih Z mul r w u)
    ⟨⟨y, in_span hy⟩, fun e => ny (congrArg Subtype.val e)⟩ span_gen
  apply nz
  apply Subtype.ext
  apply central_image Subtype.val w r rfl (fun _ _ => rfl) _ _ cen z common
  rwa [beq]

private lemma trans_induct {ι : Type} (T : Set ι) (ft : T.Finite) :
    ∀ (Z : Type) (mul : Z → Z → Z) (r : Steiner mul) (w : Z) (u : ι → Z),
      Group.IsNilpotent (r.translations w (u '' T)) := by
  classical
  induction T, ft using Set.Finite.induction_on with
  | empty =>
    intro Z mul r w u
    have e : r.translations w (u '' (∅ : Set ι)) = ⊥ := by
      unfold translations
      rw [Set.image_empty, Set.image_empty, closure_empty]
    rw [e]
    infer_instance
  | @insert p T _ ft ih =>
    intro Z mul r w u
    let S := u '' insert p T
    let H := r.translations w S
    let E := H.subtype ⁻¹' (r.L w '' S)
    have fin : E.Finite :=
      (((ft.insert _).image u).image (r.L w)).preimage H.subtype_injective.injOn
    have gen : closure E = ⊤ := closure_preimage_eq_top _
    apply by_centerless E fin gen
    intro Q _ q onto cen
    let f (i : ι) := if hi : i ∈ insert p T then
        q ⟨r.L w (u i), subset_closure (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hi))⟩ else 1
    have fi (i : ι) (hi : i ∈ insert p T) (m : r.L w (u i) ∈ H) :
        f i = q ⟨r.L w (u i), m⟩ := by simp only [f, dite_eq_left hi]
    have eq : f '' insert p T = q '' E := by
      ext y
      constructor
      · rintro ⟨i, hi, rfl⟩
        have m := Set.mem_image_of_mem (r.L w) (Set.mem_image_of_mem u hi)
        exact ⟨⟨_, subset_closure m⟩, m, (fi i hi _).symm⟩
      · rintro ⟨g, ⟨_, ⟨i, hi, rfl⟩, e⟩, rfl⟩
        have m : r.L w (u i) ∈ H := subset_closure
          (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hi))
        exact ⟨i, hi, (fi i hi m).trans (congrArg q (Subtype.ext e))⟩
    have onto' : closure (f '' insert p T) = ⊤ := by
      rw [eq, ← MonoidHom.map_closure, gen, map_top_of_surjective _ onto]
    have sym : ∀ a ∈ span (f '' insert p T), ∀ b ∈ span (f '' insert p T),
        sandwich a b = sandwich b a := by
      rw [eq]
      exact fun a ha b hb => r.span_commutes w q _ _ ha hb
    intro g hg
    exact by_span f p T ft onto' cen sym ih _ (by rw [eq]; exact Set.mem_image_of_mem q hg)

private lemma translations_nilpotent (s : Steiner op) (o : X) (S : Set X) (hf : S.Finite) :
    Group.IsNilpotent (s.translations o S) := by
  have result := trans_induct S hf X op s o id
  rw [Set.image_id] at result
  exact result

end Steiner

/- The group of triangle maps on a finite set of parameters is nilpotent. -/
public theorem nilpotentTriangles (swap : ∀ u v, op u v = op v u)
    (cancel : ∀ u v, op u (op u v) = v)
    (dist : ∀ u v w, op u (op v w) = op (op u v) (op u w))
    (o : X) (S : Set X) (hS : S.Finite) : Group.IsNilpotent (triangleGroup op o S) := by
  let s : Steiner op := ⟨swap, cancel, dist⟩
  obtain ⟨fin, hp⟩ := s.translations_three o S hS (s.translations_nilpotent o S hS)
  have le := s.subgroup_triangles o (S := S) (s.translations o S)
    (fun a ha => Subgroup.subset_closure (Set.mem_image_of_mem _ ha))
  have : Finite (triangleGroup op o S) :=
    Finite.of_injective (Subgroup.inclusion le) (Subgroup.inclusion_injective le)
  exact (hp.to_le le).isNilpotent

end MathlibExt.GroupTheory.ThreeTranspositions.Internal
