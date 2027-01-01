/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Group

/-!
# Cocycles and lifts on trees
-/

@[expose] public section

universe v

open SimpleGraph MulAction Set Filter

namespace MathlibExt.GroupTheory.TreeAction.Internal

/-! ## Integrating cocycles on trees -/

section

variable {G S X : Type*} [Group G] [Group S] {A : SimpleGraph X}

private def walkProduct (d : X → X → S) : ∀ {x y : X}, A.Walk x y → S
  | _, _, .nil => 1
  | x, _, .cons (v := v) _ w => d x v * walkProduct d w

private theorem walkProduct_concat (d : X → X → S) {x y z : X} (p : A.Walk x y) (h : A.Adj y z) :
    walkProduct d (p.concat h) = walkProduct d p * d y z := by
  induction p with
  | nil => simp [Walk.concat_nil, walkProduct]
  | cons e p ih => simp only [Walk.concat_cons, walkProduct, ih h, mul_assoc]

/-- A group-valued edge labelling of a tree which takes inverse values on opposite edges is the
multiplicative difference of a vertex labelling. -/
theorem exists_potential (hA : A.IsTree) (d : X → X → S)
    (hd : ∀ x y, A.Adj x y → d y x = (d x y)⁻¹) :
    ∃ c : X → S, ∀ x y, A.Adj x y → c x * d x y = c y := by
  obtain ⟨o⟩ := hA.connected.nonempty
  choose p hp using fun x => (hA.existsUnique_path o x).exists
  refine ⟨fun x => walkProduct d (p x), fun x y hxy => ?_⟩
  dsimp only
  by_cases h : x ∈ (p y).support
  · rw [hA.isAcyclic.path_concat (hp x) (hp y) hxy h, walkProduct_concat]
  · have h' := hA.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath (hp x) (hp y) hxy h
    rw [hA.isAcyclic.path_concat (hp y) (hp x) hxy.symm h', walkProduct_concat, hd x y hxy,
      inv_mul_cancel_right]

omit [Group S] in
private theorem constant_of_adj (hA : A.Connected) {c : X → S}
    (hc : ∀ x y, A.Adj x y → c x = c y) (x y : X) : c x = c y := by
  obtain ⟨w⟩ := hA x y
  induction w with
  | nil => rfl
  | cons h _ ih => exact (hc _ _ h).trans ih

variable [MulAction G X]

/-- The multiplicative cocycle identity for a map on the action groupoid. -/
def Cocycle (B : G → X → S) : Prop :=
  ∀ g h x, B (g * h) x = B g (h • x) * B h x

/-- An action cocycle with a compatible labelling on oriented edges of a tree is cohomologous to
a homomorphism, provided opposite labels are inverses. -/
private theorem Cocycle.integrate {B : G → X → S} (hB : Cocycle B) (hA : A.IsTree)
    (hact : ∀ g : G, ∀ x y, A.Adj x y → A.Adj (g • x) (g • y)) (d : X → X → S)
    (hd : ∀ x y, A.Adj x y → d y x = (d x y)⁻¹)
    (he : ∀ g : G, ∀ x y, A.Adj x y → d (g • x) (g • y) * B g y = B g x * d x y) :
    ∃ (f : G →* S) (c : X → S), (∀ g x, f g = c (g • x) * B g x * (c x)⁻¹) ∧
      ∀ x y, A.Adj x y → c x * d x y = c y := by
  obtain ⟨c, hc⟩ := exists_potential hA d hd
  let F (g : G) (x : X) := c (g • x) * B g x * (c x)⁻¹
  have hF (g : G) (x y : X) : F g x = F g y := by
    refine constant_of_adj hA.connected (c := F g) (fun u v huv => ?_) x y
    unfold F
    rw [← hc u v huv]
    have h' := hact g u v huv
    rw [← hc _ _ h', mul_assoc (c (g • u)) _ (B g v), he g u v huv]
    group
  obtain ⟨o⟩ := hA.connected.nonempty
  refine ⟨MonoidHom.mk' (fun g => F g o) ?_, c, fun g x => hF g o x, hc⟩
  intro g h
  rw [hF g o (h • o)]
  unfold F
  rw [mul_smul, hB]
  group

/-- Orbit representatives and transporters from each chosen representative. -/
theorem exists_orbit_selectors (G X : Type*) [Group G] [MulAction G X] :
    ∃ (r : X → X) (t : X → G), (∀ g : G, ∀ x : X, r (g • x) = r x) ∧ ∀ x, t x • r x = x := by
  let q := Quotient.mk (orbitRel G X)
  let r (x : X) := (q x).out
  have hr : ∀ g : G, ∀ x : X, r (g • x) = r x := by
    intro g x
    have he : q (g • x) = q x := Quotient.sound (orbitRel_apply.mpr ⟨g, rfl⟩)
    exact congrArg Quotient.out he
  have ht : ∀ x, ∃ g : G, g • r x = x := fun x =>
    mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact (Quotient.out_eq (q x)).symm))
  choose t ht using ht
  exact ⟨r, t, hr, ht⟩

/-- The cocycle identity for transporting a stabilizer element. -/
private theorem Cocycle.transporter {B : G → X → S} (hB : Cocycle B) {x : X} {g t u k : G}
    (h : g * t = u * k) (hk : k • x = x) : B g (t • x) * B t x = B u x * B k x := by
  rw [← hB, h, hB u k, hk]

private theorem Cocycle.exists_ordered_label {B : G → X → S} (hB : Cocycle B)
    (hact : ∀ g : G, ∀ x y, A.Adj x y → A.Adj (g • x) (g • y))
    (P : X → X → S → Prop) (hp : ∀ g : G, ∀ x y d, A.Adj x y → P x y d →
      P (g • x) (g • y) (B g x * d * (B g y)⁻¹))
    (h : ∀ x y, A.Adj x y → ∃ d : S, P x y d ∧
      ∀ k : G, k • x = x → k • y = y → d * B k y = B k x * d) :
    ∃ d : X → X → S, ∀ g : G, ∀ x y, A.Adj x y → P x y (d x y) ∧
      d (g • x) (g • y) * B g y = B g x * d x y := by
  classical
  obtain ⟨r, t, hr, ht⟩ := exists_orbit_selectors G (X × X)
  have hl : ∀ x y, ∃ d : S, A.Adj x y → P x y d ∧ ∀ k : G, k • x = x → k • y = y →
      d * B k y = B k x * d := by
    intro x y
    by_cases hxy : A.Adj x y
    · obtain ⟨d, hd⟩ := h x y hxy
      exact ⟨d, fun _ => hd⟩
    · exact ⟨1, fun ha => (hxy ha).elim⟩
  choose l hl using hl
  let d (p : X × X) := B (t p) (r p).1 * l (r p).1 (r p).2 * (B (t p) (r p).2)⁻¹
  refine ⟨fun x y => d (x, y), fun g x y hxy => ?_⟩
  let a := (r (x, y)).1
  let b := (r (x, y)).2
  let u := t (g • x, g • y)
  let v := t (x, y)
  let k := u⁻¹ * g * v
  have hxy' := ht (x, y)
  have hx : v • a = x := congrArg Prod.fst hxy'
  have hy : v • b = y := congrArg Prod.snd hxy'
  have he : r (g • x, g • y) = r (x, y) := hr g (x, y)
  have hg := ht (g • x, g • y)
  rw [he] at hg
  have ha : u • a = g • x := congrArg Prod.fst hg
  have hb : u • b = g • y := congrArg Prod.snd hg
  have hka : k • a = a := by unfold k; rw [mul_smul, hx, mul_smul, ← ha, inv_smul_smul]
  have hkb : k • b = b := by unfold k; rw [mul_smul, hy, mul_smul, ← hb, inv_smul_smul]
  have hab : A.Adj a b := by
    have := hact v⁻¹ x y hxy
    rwa [← hx, ← hy, inv_smul_smul, inv_smul_smul] at this
  constructor
  · have hp' := hp v a b _ hab (hl a b hab).1
    rw [hx, hy] at hp'
    exact hp'
  have hu : g * v = u * k := by unfold k; group
  have h₁ := hB.transporter hu hka
  have h₂ := hB.transporter hu hkb
  rw [hx] at h₁
  rw [hy] at h₂
  dsimp only [d]
  rw [he]
  change B u a * l a b * (B u b)⁻¹ * B g y = B g x * (B v a * l a b * (B v b)⁻¹)
  calc
    _ = B u a * (l a b * B k b) * (B v b)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq.mpr h₂]; group
    _ = _ := by rw [(hl a b hab).2 k hka hkb, ← mul_assoc, ← h₁]; group

/-- Glue vertex representations with the prescribed edge transports. -/
theorem Cocycle.glue_with {B : G → X → S} (hB : Cocycle B) (hA : A.IsTree)
    (hact : ∀ g : G, ∀ x y, A.Adj x y → A.Adj (g • x) (g • y))
    (hni : ∀ g : G, ∀ x y, A.Adj x y → g • x = y → g • y ≠ x)
    (P : X → X → S → Prop) (hp : ∀ g : G, ∀ x y d, A.Adj x y → P x y d →
      P (g • x) (g • y) (B g x * d * (B g y)⁻¹))
    (hr : ∀ x y d, P x y d → P y x d⁻¹)
    (h : ∀ x y, A.Adj x y → ∃ d : S, P x y d ∧
      ∀ k : G, k • x = x → k • y = y → d * B k y = B k x * d) :
    ∃ (f : G →* S) (c : X → S), (∀ g x, f g = c (g • x) * B g x * (c x)⁻¹) ∧
      ∀ x y, A.Adj x y → P x y ((c x)⁻¹ * c y) := by
  classical
  obtain ⟨d, hd⟩ := hB.exists_ordered_label hact P hp h
  let q (x y : X) := Quotient.mk (orbitRel G (X × X)) (x, y)
  let := IsWellOrder.linearOrder (α := orbitRel.Quotient G (X × X)) WellOrderingRel
  have hq (g : G) (x y : X) : q (g • x) (g • y) = q x y :=
    Quotient.sound (orbitRel_apply.mpr ⟨g, rfl⟩)
  have hn (x y : X) (hxy : A.Adj x y) : q x y ≠ q y x := by
    intro he
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact he))
    exact hni g y x hxy.symm (congrArg Prod.fst hg) (congrArg Prod.snd hg)
  let e x y := if q x y < q y x then d x y else (d y x)⁻¹
  have hi (x y : X) (hxy : A.Adj x y) : e y x = (e x y)⁻¹ := by
    rcases lt_or_gt_of_ne (hn x y hxy) with ht | ht <;> simp [e, ht, ht.not_gt]
  have he (g : G) (x y : X) (hxy : A.Adj x y) :
      e (g • x) (g • y) * B g y = B g x * e x y := by
    dsimp only [e]
    rw [hq, hq]
    split
    · exact (hd g x y hxy).2
    · rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, (hd g y x hxy.symm).2, mul_inv_cancel_right]
  obtain ⟨f, c, hf, hc⟩ := hB.integrate hA hact e hi he
  refine ⟨f, c, hf, fun x y hxy => ?_⟩
  rw [← hc x y hxy, inv_mul_cancel_left]
  unfold e
  split
  · exact (hd 1 x y hxy).1
  · exact hr _ _ _ (hd 1 y x hxy.symm).1

end

/-! ## Eventual agreement across edges -/

section

variable {G X I : Type*} [Group G] [MulAction G X] {A : SimpleGraph X}
  {U : I → Type*} [∀ i, Group (U i)] {l : Filter I}

/-- Finiteness of the edge orbits of the action. -/
def FiniteEdges (G : Type*) [Group G] [MulAction G X] (A : SimpleGraph X) : Prop :=
  ∃ F : Set (X × X), F.Finite ∧ (∀ p ∈ F, A.Adj p.1 p.2) ∧
    ∀ x y, A.Adj x y → ∃ p ∈ F, ∃ g : G, g • p.1 = x ∧ g • p.2 = y

/-- Pointwise eventual agreement of a cocycle with the given maps. -/
def Converges (B : G → X → ∀ i, U i) (r : G → ∀ i, U i) (l : Filter I) : Prop :=
  ∀ g x, ∀ᶠ i in l, B g x i = r g i

private theorem Cocycle.glue_near {B : G → X → ∀ i, U i} (hB : Cocycle B)
    (hA : A.IsTree) (hact : ∀ g : G, ∀ x y, A.Adj x y → A.Adj (g • x) (g • y))
    (hni : ∀ g : G, ∀ x y, A.Adj x y → g • x = y → g • y ≠ x)
    {r : G → ∀ i, U i} (hr : Converges B r l)
    (h : ∀ x y, A.Adj x y → ∃ d : ∀ i, U i, (∀ᶠ i in l, d i = 1) ∧
      ∀ k : G, k • x = x → k • y = y → d * B k y = B k x * d) :
    ∃ ψ : G →* (∀ i, U i), (∀ g, ∀ᶠ i in l, ψ g i = r g i) ∧
      ∀ x : X, ∀ᶠ i in l, ∀ g : G, g • x = x → ψ g i = B g x i := by
  let P (_ _ : X) (d : ∀ i, U i) := ∀ᶠ i in l, d i = 1
  have hp (g : G) (x y : X) (d : ∀ i, U i) (_ : A.Adj x y) (hd : P x y d) :
      P (g • x) (g • y) (B g x * d * (B g y)⁻¹) := by
    filter_upwards [hd, hr g x, hr g y] with i hi hx hy
    simp [hi, hx, hy]
  have hi (x y : X) (d : ∀ i, U i) (hd : P x y d) : P y x d⁻¹ :=
    hd.mono fun i hi => by simp [hi]
  obtain ⟨φ, c, hφ, hc⟩ := hB.glue_with hA hact hni P hp hi h
  obtain ⟨o⟩ := hA.connected.nonempty
  let ψ := (MulAut.conj (c o)⁻¹).toMonoidHom.comp φ
  have he (x : X) : ∀ᶠ i in l, c x i = c o i := by
    obtain ⟨w⟩ := hA.connected x o
    induction w with
    | nil => exact Eventually.of_forall fun i => rfl
    | @cons x y z hxy w ih =>
      filter_upwards [hc x y hxy, ih] with i hi he
      change (c x i)⁻¹ * c y i = 1 at hi
      exact (inv_mul_eq_one.mp hi).trans he
  have hψ (g : G) (x : X) (i : I) :
      ψ g i = (c o i)⁻¹ * (c (g • x) i * B g x i * (c x i)⁻¹) * c o i := by
    change ((c o)⁻¹ * φ g * ((c o)⁻¹)⁻¹) i = _
    rw [hφ g x, inv_inv]; rfl
  refine ⟨ψ, fun g => ?_, fun x => ?_⟩
  · filter_upwards [hr g o, he (g • o)] with i hi he'
    rw [hψ g o, hi, he']; group
  · filter_upwards [he x] with i hi g hg
    rw [hψ g x, hg, hi]; group

private theorem Cocycle.translate_label {B : G → X → ∀ i, U i} (hB : Cocycle B)
    {r : G → ∀ i, U i} (hr : Converges B r l) {x y : X}
    (h : ∀ k : G, k • x = x → k • y = y → B k x = B k y) (g : G) :
    ∃ d : ∀ i, U i, (∀ᶠ i in l, d i = 1) ∧
      ∀ k : G, k • g • x = g • x → k • g • y = g • y → d * B k (g • y) = B k (g • x) * d := by
  refine ⟨B g x * (B g y)⁻¹, ?_, fun k hx hy => ?_⟩
  · filter_upwards [hr g x, hr g y] with i hi hj
    simp [hi, hj]
  · let u := g⁻¹ * k * g
    have he : k * g = g * u := by unfold u; group
    have hux : u • x = x := by unfold u; rw [mul_smul, mul_smul, hx, inv_smul_smul]
    have huy : u • y = y := by unfold u; rw [mul_smul, mul_smul, hy, inv_smul_smul]
    have h₁ := hB.transporter he hux
    have h₂ := hB.transporter he huy
    rw [h u hux huy] at h₁
    rw [eq_mul_inv_iff_mul_eq.mpr h₁, eq_mul_inv_iff_mul_eq.mpr h₂]; group

/-- Glue converging cocycles while preserving eventual agreement. -/
theorem Cocycle.glue_eventual {B : G → X → ∀ i, U i} (hB : Cocycle B)
    (hA : A.IsTree) (hact : ∀ g : G, ∀ x y, A.Adj x y → A.Adj (g • x) (g • y))
    (hni : ∀ g : G, ∀ x y, A.Adj x y → g • x = y → g • y ≠ x)
    {r : G → ∀ i, U i} (hr : Converges B r l) (hf : FiniteEdges G A)
    (h : ∀ x y, A.Adj x y → ∀ᶠ i in l, ∀ k : G, k • x = x → k • y = y → B k x i = B k y i) :
    ∃ ψ : G →* (∀ i, U i), (∀ g, ∀ᶠ i in l, ψ g i = r g i) ∧
      ∀ x : X, ∀ᶠ i in l, ∀ g : G, g • x = x → ψ g i = B g x i := by
  classical
  obtain ⟨F, hF, ha, ho⟩ := hf
  let Good i := ∀ p ∈ F, ∀ k : G, k • p.1 = p.1 → k • p.2 = p.2 → B k p.1 i = B k p.2 i
  have hg : ∀ᶠ i in l, Good i := hF.eventually_all.mpr fun p hp => h _ _ (ha p hp)
  let C (g : G) (x : X) (i : I) := if Good i then B g x i else 1
  have hC : Cocycle C := by
    intro g k x
    funext i
    by_cases hi : Good i <;> simp [C, hi, hB g k x]
  have hcr : Converges C r l := by
    intro g x
    filter_upwards [hg, hr g x] with i hi he
    simp [C, hi, he]
  have he (p : X × X) (hp : p ∈ F) (k : G) (hx : k • p.1 = p.1) (hy : k • p.2 = p.2) :
      C k p.1 = C k p.2 := by
    funext i
    by_cases hi : Good i
    · simp [C, hi, hi p hp k hx hy]
    · simp [C, hi]
  obtain ⟨ψ, hψ, hx⟩ := hC.glue_near hA hact hni hcr (fun x y hxy => by
    obtain ⟨p, hp, g, rfl, rfl⟩ := ho x y hxy
    exact hC.translate_label hcr (he p hp) g)
  refine ⟨ψ, hψ, fun x => ?_⟩
  filter_upwards [hg, hx x] with i hi hh g hfix
  rw [hh g hfix, show C g x i = B g x i from ite_eq_left hi]

end

/-! ## Lifts of approximate representations -/

section

/-- A filtered family of maps satisfying each multiplication law eventually. -/
structure Approx (G : Type v) [Group G] where
  /-- The index type. -/
  I : Type v
  /-- The filter on the indices. -/
  l : Filter I
  /-- The filter is nontrivial. -/
  ne : l.NeBot
  /-- The target group at each index. -/
  U : I → Type v
  /-- The group law at each index. -/
  group : ∀ i, Group (U i)
  /-- The maps to the target groups. -/
  rep : G → ∀ i, U i
  /-- Each multiplication rule holds eventually. -/
  mul : ∀ x y, ∀ᶠ i in l, rep (x * y) i = rep x i * rep y i

namespace Approx

attribute [instance] group ne

variable {G : Type v} [Group G] (N : Approx G) {A : Subgroup G}

/-- An exact lift on a subgroup agreeing eventually at each of its elements. -/
structure Lift (A : Subgroup G) where
  /-- The lifted value of each element at each index. -/
  val : G → ∀ i, N.U i
  /-- Multiplication on the subgroup is preserved at every index. -/
  mul : ∀ x ∈ A, ∀ y ∈ A, ∀ i, val (x * y) i = val x i * val y i
  /-- At each subgroup element the lift eventually agrees with the given maps. -/
  near : ∀ x ∈ A, ∀ᶠ i in N.l, val x i = N.rep x i

variable {N}

/-- Approximate representations eventually preserve the identity. -/
theorem one (N : Approx G) : ∀ᶠ i in N.l, N.rep 1 i = 1 := by
  filter_upwards [N.mul 1 1] with i hi
  rw [one_mul] at hi
  exact (mul_eq_left.mp hi.symm)

/-- Approximate representations eventually respect each inverse. -/
theorem inv (N : Approx G) (x : G) : ∀ᶠ i in N.l, N.rep x⁻¹ i = (N.rep x i)⁻¹ := by
  filter_upwards [N.mul x⁻¹ x, N.one] with i hi h₁
  rw [inv_mul_cancel, h₁] at hi
  exact eq_inv_of_mul_eq_one_left hi.symm

/-- The homomorphism specified by the lift at one index. -/
def Lift.hom (a : N.Lift A) (i : N.I) : A →* N.U i :=
  MonoidHom.mk' (fun x => a.val x i) fun x y => a.mul x x.2 y y.2 i

end Approx

end

open Approx

/-! ## Vertex groups and orbit representatives -/

section

variable {G X : Type*} [Group G] {A : Subgroup G} [MulAction A X]

/-- The vertex stabilizer regarded as a subgroup of the ambient group. -/
def vertex (A : Subgroup G) [MulAction A X] (x : X) : Subgroup G :=
  (stabilizer A x).map A.subtype

/-- `Subgroup.mem_map_iff_mem` for the inclusion of `A` and the stabilizer of `x`. -/
theorem mem_vertex {g : A} {x : X} : (g : G) ∈ vertex A x ↔ g • x = x :=
  Subgroup.mem_map_iff_mem (f := A.subtype) A.subtype_injective (K := stabilizer A x) (x := g)

/-- Every vertex group lies in the acting subgroup. -/
theorem vertex_le (A : Subgroup G) [MulAction A X] (x : X) : vertex A x ≤ A :=
  Subgroup.map_subtype_le _

/-- The vertex group of a translate is the conjugate vertex group. -/
theorem vertex_conj (g : A) (x : X) :
    vertex A (g • x) = (vertex A x).map (MulAut.conj (g : G)).toMonoidHom := by
  rw [vertex, stabilizer_smul_eq_stabilizer_map_conj, vertex, Subgroup.map_map, Subgroup.map_map]
  rfl

/-- Representatives of vertex orbits and elements transporting them to the vertices. -/
structure SectionOf (A : Subgroup G) (X : Type*) [MulAction A X] where
  /-- The chosen representative of the orbit of a vertex. -/
  r : X → X
  /-- An element taking the representative to the vertex. -/
  t : X → A
  /-- The representative depends only on the orbit. -/
  invariant : ∀ g : A, ∀ x, r (g • x) = r x
  /-- The transporter returns to the original vertex. -/
  back : ∀ x, t x • r x = x
  /-- The transporter at a representative is the identity. -/
  unit : ∀ x, t (r x) = 1

namespace SectionOf

/-- A section of the action exists. -/
theorem exists_section (A : Subgroup G) (X : Type*) [MulAction A X] : Nonempty (SectionOf A X) := by
  classical
  obtain ⟨r, t, hr, ht⟩ := exists_orbit_selectors A X
  refine ⟨⟨r, fun x => if r x = x then 1 else t x, hr, ?_, ?_⟩⟩
  · intro x
    split
    · rename_i hh; rw [one_smul]; exact hh
    · exact ht x
  · intro x
    have hh : r (r x) = r x := by simpa only [ht] using (hr (t x) (r x)).symm
    rw [ite_eq_left hh]

variable (s : SectionOf A X) {N : Approx G}

/-- The representative of a representative is unchanged. -/
private theorem idem (x : X) : s.r (s.r x) = s.r x := by
  simpa only [s.back] using (s.invariant (s.t x) (s.r x)).symm

/-- The groups at the chosen representatives. -/
def marks : Set (Subgroup G) := range fun x => vertex A (s.r x)

/-- The marked group indexing the representative of a vertex. -/
def ix (x : X) : s.marks := ⟨vertex A (s.r x), mem_range_self x⟩

private theorem ix_of_smul (g : A) (x : X) : s.ix (g • x) = s.ix x := by
  apply Subtype.ext
  change vertex A (s.r (g • x)) = vertex A (s.r x)
  rw [s.invariant]

/-- The stabilizer element comparing the two chosen transports. -/
def k (g : A) (x : X) : A := (s.t (g • x))⁻¹ * g * s.t x

private theorem k_mem (g : A) (x : X) : (s.k g x : G) ∈ (s.ix x).val := by
  refine mem_vertex.mpr ?_
  unfold k
  rw [mul_smul, s.back, mul_smul, inv_smul_eq_iff, ← s.invariant g x, s.back]

variable (a : ∀ C : s.marks, N.Lift C.val)

/-- The local representation determined by the lifts and the chosen section. -/
def localRep (g : A) (x : X) : ∀ i, N.U i :=
  N.rep (s.t (g • x)) * (a (s.ix x)).val (s.k g x) * (N.rep (s.t x))⁻¹

/-- The local representations satisfy the cocycle identity. -/
theorem cocycle : Cocycle (s.localRep a) := by
  intro g h x
  have hk : s.k (g * h) x = s.k g (h • x) * s.k h x := by unfold k; rw [mul_smul]; group
  have hm : (s.k g (h • x) : G) ∈ (s.ix x).val := by
    simpa only [s.ix_of_smul] using s.k_mem g (h • x)
  have he : (a (s.ix x)).val (s.k (g * h) x) =
      (a (s.ix x)).val (s.k g (h • x)) * (a (s.ix x)).val (s.k h x) := by
    rw [hk, Subgroup.coe_mul]
    exact funext ((a _).mul _ hm _ (s.k_mem h x))
  unfold localRep
  rw [he, s.ix_of_smul, mul_smul]; group

/-- The representations agree pointwise eventually with the original approximation. -/
theorem converges : Converges (s.localRep a) (fun g => N.rep g.val) N.l := by
  intro g x
  let u := (s.t (g • x) : G)
  let v := (s.t x : G)
  have he : (s.k g x : G) = u⁻¹ * g.val * v := rfl
  filter_upwards [(a _).near _ (s.k_mem g x), N.mul (u⁻¹ * g.val) v, N.mul u⁻¹ g.val, N.inv u]
    with i hi h₁ h₂ h₃
  change N.rep u i * (a (s.ix x)).val (s.k g x) i * (N.rep v i)⁻¹ = N.rep g.val i
  rw [hi, he, h₁, h₂, h₃]; group

/-- The local representation on the stabilizer is conjugate to its marked lift. -/
theorem at_stabilizer (g : A) (x : X) (h : g • x = x) (i : N.I) :
    s.localRep a g x i = N.rep (s.t x) i *
      (a (s.ix x)).val ((s.t x : G)⁻¹ * g.val * s.t x) i * (N.rep (s.t x) i)⁻¹ := by
  unfold localRep k
  rw [h]; rfl

end SectionOf

variable [MulAction G X]

/-- The stabilizer in the top subgroup has the original stabilizer as its image. -/
theorem vertex_top (x : X) : vertex (⊤ : Subgroup G) x = stabilizer G x := by
  ext g
  exact mem_vertex (g := (⟨g, Subgroup.mem_top _⟩ : (⊤ : Subgroup G)))

end

/-! ## Evaluation at representatives -/

section

variable {G X : Type*} [Group G] {A : Subgroup G} [MulAction A X]

namespace Approx

variable {N : Approx G}

/-- Regard a homomorphism into the product as a lift on its subgroup. -/
noncomputable def liftOfHom (ψ : A →* (∀ i, N.U i))
    (h : ∀ g : A, ∀ᶠ i in N.l, ψ g i = N.rep g i) : N.Lift A := by
  classical
  let b (g : G) := if hg : g ∈ A then ψ ⟨g, hg⟩ else 1
  have hb (g : G) (hg : g ∈ A) : b g = ψ ⟨g, hg⟩ := dite_eq_left hg
  refine ⟨b, fun x hx y hy i => ?_, fun x hx => ?_⟩
  · rw [hb _ (A.mul_mem hx hy), hb x hx, hb y hy]
    exact congrFun (map_mul ψ (⟨x, hx⟩ : A) ⟨y, hy⟩) i
  · rw [hb x hx]; exact h ⟨x, hx⟩

/-- Evaluation of a lift obtained from a homomorphism. -/
theorem liftOfHom_apply (ψ : A →* (∀ i, N.U i))
    (h : ∀ g : A, ∀ᶠ i in N.l, ψ g i = N.rep g i) (g : A) :
    (liftOfHom ψ h).val g = ψ g := dite_eq_left g.property

end Approx

namespace SectionOf

variable (s : SectionOf A X) {N : Approx G} (a : ∀ C : s.marks, N.Lift C.val)

/-- The induced cocycle agrees with the lift at an orbit representative. -/
theorem at_rep (x : X) : ∀ᶠ i in N.l, ∀ g : A, g • s.r x = s.r x →
    s.localRep a g (s.r x) i = (a (s.ix x)).val g i := by
  have he : s.ix (s.r x) = s.ix x := Subtype.ext (congrArg (vertex A) (s.idem x))
  filter_upwards [N.one] with i hi g hg
  rw [s.at_stabilizer a g _ hg, he, s.unit, Subgroup.coe_one, hi]
  simp

end SectionOf

end

end MathlibExt.GroupTheory.TreeAction.Internal
