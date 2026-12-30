/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OneRelatorStaggered
public import Mathlib.Order.Lex
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Voltage covers of a rose
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorPowerResiduallyFiniteKourovka8Problem68Wanted
namespace FiniteCovers.Staggered

open RegularWreathProduct

abbrev Fr := FreeGroup (Fin 2)
abbrev Edge (V : Type) := Fin 2 × V

variable {V : Type}

/-- A partition of the free group respected by left translation. -/
structure Orbit (V : Type) where
  pt : Fr → V
  stable : ∀ {x y}, pt x = pt y → ∀ z, pt (z * x) = pt (z * y)

namespace Orbit

def edge (v : Orbit V) (x : Fr) (k : Edge Fr) : Edge V := (k.1, v.pt (k.2 * x))

def atEdge (v : Orbit V) (x : Fr) (k : Edge Fr × Bool) : Edge V × Bool :=
  (v.edge x k.1, k.2)

abbrev trace (w : Word (Fin 2)) := traceEdges (MonoidHom.id Fr) w 1

def path (v : Orbit V) (w : Word (Fin 2)) (x : Fr) := (trace w).map (v.atEdge x)

def slots (w : Word (Fin 2)) := (trace w).map Prod.fst

theorem slots_path (v : Orbit V) (w : Word (Fin 2)) (x : Fr) :
    (v.path w x).map Prod.fst = (slots w).map (v.edge x) := by
  simp only [path, slots, List.map_map]
  rfl

theorem path_eq (v : Orbit V) (w : Word (Fin 2)) {x y : Fr} (h : v.pt x = v.pt y) :
    v.path w x = v.path w y := by
  apply List.map_congr_left
  intro k _
  simp [atEdge, edge, v.stable h]

theorem path_cons (v : Orbit V) (i : Fin 2) (b : Bool) (w : Word (Fin 2)) (x : Fr) :
    v.path ((i,b) :: w) x =
      ((i, v.pt (if b then x else FreeGroup.of i * x)), b) ::
        v.path w (if b then (FreeGroup.of i)⁻¹ * x else FreeGroup.of i * x) := by
  have tr (l : Word (Fin 2)) (s : Fr) :
      traceEdges (MonoidHom.id Fr) l s = (trace l).map fun p ↦ ((p.1.1, p.1.2 * s), p.2) := by
    suffices h : ∀ t : Fr, traceEdges (MonoidHom.id Fr) l (t * s) =
        (traceEdges (MonoidHom.id Fr) l t).map fun p ↦ ((p.1.1, p.1.2 * s), p.2) by
      simpa [trace] using h 1
    intro t
    induction l generalizing t with
    | nil => rfl
    | cons p l ih => rcases p with ⟨j, _ | _⟩ <;> simp [traceEdges, ← mul_assoc, ih]
  cases b <;> simp only [path, trace, traceEdges, List.map_cons, ↓reduceIte, Bool.false_eq_true]
    <;> (conv_lhs => arg 2; rw [tr, List.map_map])
    <;> simp [atEdge, edge, trace, Function.comp_def, mul_assoc]

open Classical in
noncomputable def graph (v : Orbit V) (k : Edge V) : V × V :=
  (k.2, v.pt ((FreeGroup.of k.1)⁻¹ * Function.invFun v.pt k.2))

theorem graph_pt (v : Orbit V) (i : Fin 2) (x : Fr) :
    v.graph (i, v.pt x) = (v.pt x, v.pt ((FreeGroup.of i)⁻¹ * x)) := by
  exact Prod.ext rfl (v.stable (Function.invFun_eq (f := v.pt) ⟨x, rfl⟩) _)

theorem runs (v : Orbit V) (w : Word (Fin 2)) (x : Fr) :
    Runs v.graph (v.pt x) (v.path w x) (v.pt ((FreeGroup.mk w)⁻¹ * x)) := by
  induction w generalizing x with
  | nil => simp [Runs, path, trace, traceEdges, ← FreeGroup.one_eq_mk]
  | cons p l ih =>
    rcases p with ⟨i, b⟩
    rw [path_cons, Runs, graph_pt]
    cases b
    · rw [show FreeGroup.mk ((i, false) :: l) = (FreeGroup.of i)⁻¹ * FreeGroup.mk l from rfl]
      simpa [mul_assoc] using ih (FreeGroup.of i * x)
    · rw [show FreeGroup.mk ((i, true) :: l) = FreeGroup.of i * FreeGroup.mk l from rfl]
      simpa [mul_assoc] using ih ((FreeGroup.of i)⁻¹ * x)

theorem project (v : Orbit V) (w : Word (Fin 2)) (x : Fr) :
    (v.path w x).map (fun k ↦ (k.1.1, k.2)) = w := by
  induction w generalizing x with
  | nil => rfl
  | cons p l ih => cases p; rw [path_cons, List.map_cons, ih]

theorem cyclic (v : Orbit V) {w : Word (Fin 2)} (h : FreeGroup.IsCyclicallyReduced w) (x : Fr) :
    FreeGroup.IsCyclicallyReduced (v.path w x) := by
  rw [← v.project w x] at h
  refine ⟨?_, ?_⟩
  · have red := h.isReduced
    rw [FreeGroup.IsReduced, List.isChain_map] at red
    exact red.imp fun _ _ he eq ↦ he (congrArg (fun k : Edge V ↦ k.1) eq)
  · intro a ha b hb eq
    apply h.2 (a.1.1, a.2) _ (b.1.1, b.2) _ (congrArg (fun k : Edge V ↦ k.1) eq)
    · rw [List.getLast?_map]; exact Option.mem_map.mpr ⟨a, ha, rfl⟩
    · rw [List.head?_map]; exact Option.mem_map.mpr ⟨b, hb, rfl⟩

theorem map_path {A : Type} [Group A] (v : Orbit V) (a : Fin 2 → A) (w : Word (Fin 2)) (x : Fr) :
    pathProd (fun k ↦ a k.1) (v.path w x) = FreeGroup.lift a (FreeGroup.mk w) := by
  induction w generalizing x with
  | nil => simp [path, trace, traceEdges, pathProd, ← FreeGroup.one_eq_mk]
  | cons p l ih =>
    rcases p with ⟨i, b⟩
    rw [path_cons, pathProd, ih]
    cases b
    · rw [show FreeGroup.mk ((i, false) :: l) = (FreeGroup.of i)⁻¹ * FreeGroup.mk l from rfl]
      simp
    · rw [show FreeGroup.mk ((i, true) :: l) = FreeGroup.of i * FreeGroup.mk l from rfl]
      simp

theorem rootless (v : Orbit V) {w : Word (Fin 2)} (h : Rootless w) (x : Fr) :
    Rootless (v.path w x) := by
  rintro ⟨s, k, hk, he⟩
  have eq : FreeGroup.map (Prod.fst : Edge V → Fin 2) (FreeGroup.mk (v.path w x)) =
      FreeGroup.mk w := by
    generalize hL : v.path w x = L
    have hm : FreeGroup.map (Prod.fst : Edge V → Fin 2) (FreeGroup.mk L) =
        FreeGroup.mk (L.map fun p ↦ (p.1.1, p.2)) := by
      clear hL he
      induction L with
      | nil => simp [← FreeGroup.one_eq_mk]
      | cons p l ih =>
        rcases p with ⟨e, b⟩
        rw [List.map_cons]
        change FreeGroup.map Prod.fst (FreeGroup.mk [(e,b)] * FreeGroup.mk l) =
          FreeGroup.mk [(e.1,b)] * FreeGroup.mk (l.map fun p ↦ (p.1.1,p.2))
        rw [map_mul, ih]
        congr 1
    rw [hm, ← hL, project]
  rw [he, map_pow] at eq
  exact h ⟨_, k, hk, eq.symm⟩

/-- Signed edge voltage together with the endpoint of a walk in the universal cover. -/
def reader (v : Orbit V) (a : Edge V → ℚ) : Fr →* (Multiplicative ℚ ≀ᵣ Fr) :=
  FreeGroup.lift fun i ↦ ⟨fun x ↦ .ofAdd (a (i, v.pt x)), FreeGroup.of i⟩

theorem reader_right (v : Orbit V) (a : Edge V → ℚ) (x : Fr) : (v.reader a x).right = x := by
  have h : rightHom.comp (v.reader a) = MonoidHom.id _ := by ext i; simp [reader]
  exact DFunLike.congr_fun h x

def cost (v : Orbit V) (a : Edge V → ℚ) (w x : Fr) := ((v.reader a w).left x).toAdd

theorem cost_mul (v : Orbit V) (a : Edge V → ℚ) (w u x : Fr) :
    v.cost a (w * u) x = v.cost a w x + v.cost a u (w⁻¹ * x) := by
  simp [cost, reader_right]

theorem cost_one (v : Orbit V) (a : Edge V → ℚ) (x : Fr) : v.cost a 1 x = 0 := by simp [cost]

theorem cost_path (v : Orbit V) (a : Edge V → ℚ) (w : Word (Fin 2)) (x : Fr) :
    v.cost a (FreeGroup.mk w) x = voltage a (v.path w x) := by
  induction w generalizing x with
  | nil => simp [path, trace, traceEdges, voltage, ← FreeGroup.one_eq_mk, cost_one]
  | cons p l ih =>
    rcases p with ⟨i, b⟩
    rw [path_cons, voltage]
    cases b
    · rw [show FreeGroup.mk ((i, false) :: l) = (FreeGroup.of i)⁻¹ * FreeGroup.mk l from rfl,
        cost_mul, ih]
      simp [cost, reader]
    · rw [show FreeGroup.mk ((i, true) :: l) = FreeGroup.of i * FreeGroup.mk l from rfl,
        cost_mul, ih]
      simp [cost, reader]

theorem cost_congr (v : Orbit V) (a : Edge V → ℚ) {x y : Fr} (h : v.pt x = v.pt y) (w : Fr) :
    v.cost a w x = v.cost a w y := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep w
  change v.cost a (FreeGroup.mk l) x = v.cost a (FreeGroup.mk l) y
  rw [cost_path, cost_path, v.path_eq _ h]

def next (v : Orbit V) (a : Edge V → ℚ) : Orbit (V × ℚ) where
  pt x := (v.pt x, v.cost a x⁻¹ 1)
  stable := by
    intro x y he z
    obtain ⟨e, c⟩ := Prod.mk.inj he
    refine Prod.ext (v.stable e z) ?_
    simp only [mul_inv_rev, cost_mul, c, inv_inv, mul_one, v.cost_congr a e]

section Lift

variable {w : Word (Fin 2)}

def Before [LinearOrder (Edge V)] (v : Orbit V) (w : Word (Fin 2)) (x y : Fr) : Prop :=
  (∀ k ∈ slots w, ∃ u ∈ slots w, v.edge x u < v.edge y k) ∧
  (∀ k ∈ slots w, ∃ u ∈ slots w, v.edge x k < v.edge y u)

def Ordered [LinearOrder (Edge V)] (v : Orbit V) (w : Word (Fin 2)) : Prop :=
  ∀ x y, v.pt x ≠ v.pt y → v.Before w x y ∨ v.Before w y x

/-- At each lift, edges over an old edge are ordered by the new height. -/
@[instance_reducible]
noncomputable def liftedOrder [LinearOrder (Edge V)] : LinearOrder (Edge (V × ℚ)) :=
  LinearOrder.lift' (fun e : Edge (V × ℚ) ↦ toLex ((e.1, e.2.1), e.2.2)) (by
    rintro ⟨x, a, s⟩ ⟨y, b, t⟩ h
    simpa [and_assoc] using h)

theorem next_ordered [LinearOrder (Edge V)] {v : Orbit V} (a : Edge V → ℚ) (h : v.Ordered w) :
    @Ordered (V × ℚ) (liftedOrder (V := V)) (v.next a) w := by
  let _ := liftedOrder (V := V)
  have compare (x y : Fr) (i j : Edge Fr) :
      (v.next a).edge x i < (v.next a).edge y j ↔ v.edge x i < v.edge y j ∨
        v.edge x i = v.edge y j ∧ v.cost a (i.2 * x)⁻¹ 1 < v.cost a (j.2 * y)⁻¹ 1 :=
    Prod.Lex.toLex_lt_toLex
  have lift (x y : Fr) (he : v.Before w x y) : (v.next a).Before w x y := by
    constructor
    · intro i hi
      obtain ⟨j, hj, hlt⟩ := he.1 i hi
      exact ⟨j, hj, (compare _ _ _ _).mpr (.inl hlt)⟩
    · intro i hi
      obtain ⟨j, hj, hlt⟩ := he.2 i hi
      exact ⟨j, hj, (compare _ _ _ _).mpr (.inl hlt)⟩
  have same (x y : Fr) (he : v.pt x = v.pt y) (hlt : v.cost a x⁻¹ 1 < v.cost a y⁻¹ 1) :
      (v.next a).Before w x y := by
    have lt (k : Edge Fr) : (v.next a).edge x k < (v.next a).edge y k := by
      rw [compare]
      refine .inr ⟨by simp [edge, v.stable he], ?_⟩
      simp only [mul_inv_rev, cost_mul, inv_inv, mul_one, v.cost_congr a he]
      exact add_lt_add_left hlt _
    exact ⟨fun k hk ↦ ⟨k, hk, lt k⟩, fun k hk ↦ ⟨k, hk, lt k⟩⟩
  intro x y hne
  by_cases he : v.pt x = v.pt y
  · rcases lt_trichotomy (v.cost a x⁻¹ 1) (v.cost a y⁻¹ 1) with hl | hl | hl
    · exact .inl (same _ _ he hl)
    · exact (hne (Prod.ext he hl)).elim
    · exact .inr (same _ _ he.symm hl)
  · exact (h x y he).imp (lift _ _) (lift _ _)

theorem slots_ne (w : Word (Fin 2)) (h : w ≠ []) : (slots w).toFinset.Nonempty := by
  rw [List.toFinset_nonempty_iff]
  intro eq
  have := congrArg List.length eq
  simp [slots, trace, traceEdges_length, h] at this

theorem family [LinearOrder (Edge V)] (v : Orbit V) (hw : w ≠ [])
    (hr : FreeGroup.IsCyclicallyReduced w) (hp : Rootless w) (ho : v.Ordered w)
    (J : Finset Fr) (hs : Set.InjOn v.pt J)
    (hloop : ∀ x ∈ J, v.pt ((FreeGroup.mk w)⁻¹ * x) = v.pt x)
    {P : Set (Edge V)} (hP : P.Finite) (he : ∀ x ∈ J, InEdges P (v.path w x)) :
    ∃ lo hi, Family v.graph P J (v.path w) lo hi := by
  classical
  choose lo hlo hmin using fun x ↦ (slots w).toFinset.exists_min_image (v.edge x) (slots_ne w hw)
  choose hi hhi hmax using fun x ↦ (slots w).toFinset.exists_max_image (v.edge x) (slots_ne w hw)
  have sorted (x y : Fr) (h : v.Before w x y) :
      v.edge x (lo x) < v.edge y (lo y) ∧ v.edge x (hi x) < v.edge y (hi y) := by
    obtain ⟨k, hk, hlt⟩ := h.1 _ (List.mem_toFinset.mp (hlo y))
    obtain ⟨j, hj, hgt⟩ := h.2 _ (List.mem_toFinset.mp (hhi x))
    exact ⟨lt_of_le_of_lt (hmin x _ (List.mem_toFinset.mpr hk)) hlt,
      lt_of_lt_of_le hgt (hmax y _ (List.mem_toFinset.mpr hj))⟩
  refine ⟨fun x ↦ v.edge x (lo x), fun x ↦ v.edge x (hi x), hP, ?_, he,
    fun x _ ↦ v.cyclic hr x, fun x _ ↦ v.rootless hp x, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨_, by simpa only [hloop x hx] using v.runs w x⟩
  · intro x _
    rw [slots_path]
    exact List.mem_map.mpr ⟨_, List.mem_toFinset.mp (hlo x), rfl⟩
  · intro x _
    rw [slots_path]
    exact List.mem_map.mpr ⟨_, List.mem_toFinset.mp (hhi x), rfl⟩
  · intro x _ k hk
    rw [slots_path] at hk
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
    exact ⟨hmin x i (List.mem_toFinset.mpr hi), hmax x i (List.mem_toFinset.mpr hi)⟩
  · intro x hx y hy hn
    exact (ho x y fun h ↦ hn (hs hx hy h)).imp (sorted x y) (sorted y x)

end Lift

section Tower

variable {w : Word (Fin 2)} {T U : Finset Fr}

def placed (v : Orbit V) (k : Edge Fr) : Edge V := (k.1, v.pt k.2)

def Closed (v : Orbit V) (T : Finset Fr) : Prop := ∀ t ∈ T, v.pt t⁻¹ = v.pt 1

def Faces (v : Orbit V) (w : Word (Fin 2)) (U : Finset Fr) : Prop :=
  ∀ x ∈ U, v.pt ((FreeGroup.mk w)⁻¹ * x) = v.pt x

def Preserved (w : Word (Fin 2)) (U T : Finset Fr) : Prop :=
  ∀ {X : Type} (v : Orbit X), v.Closed T → v.Faces w U → ∀ a : Edge X → ℚ,
    (∀ x ∈ U, voltage a (v.path w x) = 0) → ∀ t ∈ T, v.cost a t 1 = 0

open Classical in
noncomputable def collisions (v : Orbit V) (D : Finset Fr) :=
  (D ×ˢ D).filter (fun p ↦ v.pt p.1 = v.pt p.2)

theorem mem_collisions (v : Orbit V) (D : Finset Fr) (p : Fr × Fr) :
    p ∈ v.collisions D ↔ p ∈ D ×ˢ D ∧ v.pt p.1 = v.pt p.2 := by
  classical
  exact Finset.mem_filter

theorem lift_collision (v : Orbit V) (D : Finset Fr) (a : Edge V → ℚ)
    (hm : (v.collisions D).card ≤ ((v.next a).collisions D).card) :
    ∀ x ∈ D, ∀ y ∈ D, v.pt x = v.pt y → v.cost a x⁻¹ 1 = v.cost a y⁻¹ 1 := by
  classical
  have sub : (v.next a).collisions D ⊆ v.collisions D := by
    intro p hp
    obtain ⟨hp, he⟩ := ((v.next a).mem_collisions D p).mp hp
    exact (v.mem_collisions D p).mpr ⟨hp, congrArg Prod.fst he⟩
  have eq := Finset.eq_of_subset_of_card_le sub hm
  intro x hx y hy he
  have mem : (x, y) ∈ v.collisions D :=
    (v.mem_collisions _ _).mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, he⟩
  rw [← eq] at mem
  exact congrArg Prod.snd (((v.next a).mem_collisions _ _).mp mem).2

def vertices (P : Finset (Edge Fr)) : Finset Fr :=
  P.image Prod.snd ∪ P.image (fun k ↦ (FreeGroup.of k.1)⁻¹ * k.2)

private theorem descend {X Y : Type} (s : Set X) (q : X → Y) (a : X → ℚ)
    (h : ∀ x ∈ s, ∀ y ∈ s, q x = q y → a x = a y) :
    ∃ f : Y → ℚ, ∀ x ∈ s, f (q x) = -a x := by
  classical
  refine ⟨fun y ↦ if e : ∃ x ∈ s, q x = y then -a e.choose else 0, ?_⟩
  intro x hx
  have he : ∃ y ∈ s, q y = q x := ⟨x, hx, rfl⟩
  simp only [he, ↓reduceDIte, h _ he.choose_spec.1 x hx he.choose_spec.2]

theorem lift_exact (v : Orbit V) (P : Finset (Edge Fr)) (a : Edge V → ℚ)
    (hm : (v.collisions (vertices P)).card ≤ ((v.next a).collisions (vertices P)).card) :
    Exact v.graph (v.placed '' (P : Set (Edge Fr))) a := by
  classical
  obtain ⟨f, hf⟩ := descend (vertices P) v.pt (fun x ↦ v.cost a x⁻¹ 1) (v.lift_collision _ a hm)
  refine ⟨f, ?_⟩
  rintro _ ⟨⟨i, x⟩, hx, rfl⟩
  have hx' : x ∈ vertices P := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i,x), hx, rfl⟩)
  have hy : (FreeGroup.of i)⁻¹ * x ∈ vertices P :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,x), hx, rfl⟩)
  change a (i, v.pt x) = f (v.graph (i, v.pt x)).1 - f (v.graph (i, v.pt x)).2
  rw [graph_pt]
  change a (i, v.pt x) = f (v.pt x) - f (v.pt ((FreeGroup.of i)⁻¹ * x))
  rw [hf x hx', hf _ hy, mul_inv_rev, inv_inv, cost_mul, inv_inv, mul_one]
  have hgen : v.cost a (FreeGroup.of i) x = a (i, v.pt x) := by simp [cost, reader]
  rw [hgen]
  ring

theorem minimal (w : Word (Fin 2)) (U T : Finset Fr) (P : Finset (Edge Fr))
    (keep : Preserved w U T) :
    ∃ (X : Type) (v : Orbit X) (_ : LinearOrder (Edge X)), v.Ordered w ∧ v.Faces w U ∧
      v.Closed T ∧ ∀ a : Edge X → ℚ, (∀ x ∈ U, voltage a (v.path w x) = 0) →
        Exact v.graph (v.placed '' (P : Set (Edge Fr))) a := by
  classical
  let D := vertices P
  let Good (n : ℕ) := ∃ (X : Type) (v : Orbit X) (_ : LinearOrder (Edge X)),
    v.Ordered w ∧ v.Faces w U ∧ v.Closed T ∧ (v.collisions D).card = n
  have ex : ∃ n, Good n := by
    let v : Orbit Unit := ⟨fun _ ↦ (), by simp⟩
    let o : LinearOrder (Edge Unit) := LinearOrder.lift' Prod.fst (by
      rintro ⟨x, _⟩ ⟨y, _⟩ h; simp_all)
    exact ⟨_, Unit, v, o, fun _ _ h ↦ (h rfl).elim, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩
  obtain ⟨X, v, o, ho, hf, hc, he⟩ := Nat.find_spec ex
  refine ⟨X, v, o, ho, hf, hc, ?_⟩
  intro a ha
  have hf' : (v.next a).Faces w U := by
    intro x hx
    refine Prod.ext (hf x hx) ?_
    change v.cost a ((FreeGroup.mk w)⁻¹ * x)⁻¹ 1 = v.cost a x⁻¹ 1
    simp only [mul_inv_rev, inv_inv, cost_mul, mul_one, cost_path, ha x hx, add_zero]
  have hc' : (v.next a).Closed T := by
    intro t ht
    refine Prod.ext (hc t ht) ?_
    change v.cost a (t⁻¹)⁻¹ 1 = v.cost a 1⁻¹ 1
    simp only [inv_inv, inv_one, keep v hc hf a ha t ht, cost_one]
  apply lift_exact
  rw [show vertices P = D from rfl, he]
  exact Nat.find_min' ex ⟨_, v.next a, liftedOrder (V := X), next_ordered a ho, hf', hc', rfl⟩

private theorem representatives (f : Fr → V) (S : Finset Fr) :
    ∃ J ⊆ S, Set.InjOn f J ∧ ∀ x ∈ S, ∃ y ∈ J, f x = f y := by
  classical
  let pick (z : V) := if h : ∃ x ∈ S, f x = z then h.choose else 1
  have hw (x : Fr) (hx : x ∈ S) : pick (f x) ∈ S ∧ f (pick (f x)) = f x := by
    have h : ∃ y ∈ S, f y = f x := ⟨x, hx, rfl⟩
    unfold pick
    rw [dite_eq_left h]
    exact h.choose_spec
  refine ⟨S.image (pick ∘ f), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact (hw y hy).1
  · intro x hx y hy he
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.mp hy
    simp only [Function.comp_apply, (hw x hx').2, (hw y hy').2] at he
    exact congrArg pick he
  · exact fun x hx ↦ ⟨_, Finset.mem_image_of_mem _ hx, (hw x hx).2.symm⟩

theorem terminal (hw : w ≠ []) (hr : FreeGroup.IsCyclicallyReduced w) (hp : Rootless w)
    (keep : Preserved w U T) (P : Finset (Edge Fr))
    (he : ∀ x ∈ U, ∀ k ∈ slots w, (k.1, k.2 * x) ∈ P) :
    ∃ (X : Type) (v : Orbit X), v.Closed T ∧
      (∀ x ∈ U, ((v.path w x).map Prod.fst).Nodup) ∧
      ∀ {H : Type} [Group H] (a : Edge X → H), (∀ x ∈ U, pathProd a (v.path w x) = 1) →
        Potential v.graph (v.placed '' (P : Set (Edge Fr))) a := by
  classical
  obtain ⟨X, v, o, ho, hf, hc, tight⟩ := minimal w U T P keep
  obtain ⟨J, hJ, hinj, reps⟩ := representatives v.pt U
  have hP : (v.placed '' (P : Set (Edge Fr))).Finite := P.finite_toSet.image _
  obtain ⟨lo, hi, hF⟩ := v.family hw hr hp ho J hinj (fun x hx ↦ hf x (hJ hx)) hP (by
    intro x hx e he'
    rw [slots_path] at he'
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he'
    exact ⟨_, he x (hJ hx) k hk, rfl⟩)
  have C := hF.collapse (by
    intro a ha
    apply tight
    intro x hx
    obtain ⟨y, hy, eq⟩ := reps x hx
    rw [v.path_eq w eq, ha y hy])
  refine ⟨X, v, hc, ?_, fun a ha ↦ C.exactness a fun x hx ↦ ha x (hJ hx)⟩
  intro x hx
  obtain ⟨y, hy, eq⟩ := reps x hx
  rw [v.path_eq w eq]
  exact C.simple y hy

end Tower

section Consequences

abbrev quot (w : Word (Fin 2)) := PresentedGroup.mk ({FreeGroup.mk w} : Set Fr)

variable {w : Word (Fin 2)} {U T : Finset Fr}

theorem closed_mul (v : Orbit V) {x y : Fr} (hx : v.pt x⁻¹ = v.pt 1)
    (hy : v.pt y⁻¹ = v.pt 1) : v.pt (x * y)⁻¹ = v.pt 1 := by
  rw [mul_inv_rev, v.stable hx, mul_one, hy]

theorem closed_inv (v : Orbit V) {x : Fr} (hx : v.pt x⁻¹ = v.pt 1) :
    v.pt (x⁻¹)⁻¹ = v.pt 1 := by
  simpa using (v.stable hx x).symm

theorem finite_witness {z : Fr} (h : quot w z = 1) :
    ∃ S : Finset Fr, ∀ {X : Type} (v : Orbit X), v.Faces w S → v.pt z⁻¹ = v.pt 1 := by
  classical
  have hz := PresentedGroup.mk_eq_one_iff.mp h
  clear h
  unfold Subgroup.normalClosure at hz
  induction hz using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨u, hu, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hy
    obtain rfl := Set.mem_singleton_iff.mp hu
    obtain ⟨c, rfl⟩ := isConj_iff.mp hc
    refine ⟨{c⁻¹}, ?_⟩
    intro X v hf
    have H := v.stable (hf c⁻¹ (Finset.mem_singleton_self _)) c
    simpa only [mul_inv_rev, inv_inv, mul_inv_cancel] using H
  | one => exact ⟨∅, fun _ _ ↦ by rw [inv_one]⟩
  | inv x _ ih =>
    obtain ⟨S, hS⟩ := ih
    exact ⟨S, fun v hf ↦ v.closed_inv (hS v hf)⟩
  | mul x y _ _ ix iy =>
    obtain ⟨S, hS⟩ := ix
    obtain ⟨T, hT⟩ := iy
    exact ⟨S ∪ T, fun v hf ↦ v.closed_mul
      (hS v fun i hi ↦ hf i (Finset.mem_union_left _ hi))
      (hT v fun i hi ↦ hf i (Finset.mem_union_right _ hi))⟩

theorem finite_witnesses (h : ∀ z ∈ T, quot w z = 1) :
    ∃ S : Finset Fr, 1 ∈ S ∧ ∀ {X : Type} (v : Orbit X), v.Faces w S → v.Closed T := by
  classical
  choose f hf using fun z : T ↦ finite_witness (h z z.property)
  refine ⟨insert 1 (Finset.univ.biUnion f), Finset.mem_insert_self _ _, ?_⟩
  intro X v hV t ht
  apply hf ⟨t, ht⟩ v
  exact fun i hi ↦ hV i (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨⟨t, ht⟩, Finset.mem_univ _, hi⟩))

theorem next_faces {v : Orbit V} (hf : v.Faces w U) {a : Edge V → ℚ}
    (ha : ∀ x ∈ U, voltage a (v.path w x) = 0) : (v.next a).Faces w U := by
  intro x hx
  refine Prod.ext (hf x hx) ?_
  change v.cost a ((FreeGroup.mk w)⁻¹ * x)⁻¹ 1 = v.cost a x⁻¹ 1
  simp only [mul_inv_rev, inv_inv, cost_mul, mul_one, cost_path, ha x hx, add_zero]

theorem cost_of_closed {v : Orbit V} {a : Edge V → ℚ} {t : Fr}
    (h : (v.next a).pt t⁻¹ = (v.next a).pt 1) : v.cost a t 1 = 0 := by
  have e : v.cost a (t⁻¹)⁻¹ 1 = v.cost a 1⁻¹ 1 := congrArg Prod.snd h
  simpa only [inv_inv, inv_one, cost_one] using e

theorem detect (hw : w ≠ []) (hr : FreeGroup.IsCyclicallyReduced w) (hp : Rootless w)
    (keep : Preserved w U T) :
    (∀ t ∈ T, quot w t = 1) ∧ ∃ (X : Type) (v : Orbit X), v.Closed T ∧
      ∀ x ∈ U, ((v.path w x).map Prod.fst).Nodup := by
  classical
  let P := (U.biUnion fun x ↦ ((slots w).toFinset.image fun k ↦ (k.1, k.2 * x))) ∪
    (T.biUnion fun t ↦ (slots t.toWord).toFinset)
  obtain ⟨X, v, hc, hn, he⟩ := terminal hw hr hp keep P (by
    intro x hx k hk
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x, hx,
      Finset.mem_image.mpr ⟨k, List.mem_toFinset.mpr hk, rfl⟩⟩))
  refine ⟨?_, X, v, hc, hn⟩
  intro t ht
  let a (i : Fin 2) := quot w (FreeGroup.of i)
  have ha : FreeGroup.lift a = quot w := by ext i; simp [a]
  have pot := he (fun k ↦ a k.1) fun x _ ↦ by
    rw [map_path, ha]
    exact PresentedGroup.one_of_mem (Set.mem_singleton _)
  have run : Runs v.graph (v.pt 1) (v.path t.toWord 1) (v.pt 1) := by
    simpa only [FreeGroup.mk_toWord, mul_one, hc t ht] using v.runs t.toWord 1
  have good : InEdges (v.placed '' (P : Set (Edge Fr))) (v.path t.toWord 1) := by
    intro e he
    rw [slots_path] at he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    refine ⟨k, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨t, ht, List.mem_toFinset.mpr hk⟩), ?_⟩
    simp [placed, edge]
  have hh := run.eq_one good pot
  rwa [map_path, FreeGroup.mk_toWord, ha] at hh

theorem simple (hw : w ≠ []) (hr : FreeGroup.IsCyclicallyReduced w) (hp : Rootless w) :
    ((traceEdges (quot w) w 1).map Prod.fst).Nodup := by
  classical
  let A := (slots w).toFinset.image Prod.snd
  let T := ((A ×ˢ A).filter (fun p ↦ quot w p.1 = quot w p.2)).image (fun p ↦ p.1⁻¹ * p.2)
  have ht : ∀ z ∈ T, quot w z = 1 := by
    intro z hz
    obtain ⟨⟨x,y⟩, hxy, rfl⟩ := Finset.mem_image.mp hz
    rw [map_mul, map_inv, (Finset.mem_filter.mp hxy).2, inv_mul_cancel]
  obtain ⟨U, hu, hU⟩ := finite_witnesses ht
  have keep : Preserved w U T := by
    intro X v _ hf a ha t ht
    exact cost_of_closed (hU (v.next a) (next_faces hf ha) t ht)
  obtain ⟨X, v, hc, hn⟩ := (detect hw hr hp keep).2
  have nod := hn 1 hu
  rw [slots_path] at nod
  let b : Orbit (PresentedGroup ({FreeGroup.mk w} : Set Fr)) :=
    ⟨quot w, fun h z ↦ by rw [map_mul, map_mul, h]⟩
  have eq (l : Word (Fin 2)) (x : Fr) :
      (traceEdges (quot w) l (quot w x)).map Prod.fst = (b.path l x).map Prod.fst := by
    induction l generalizing x with
    | nil => rfl
    | cons p t ih =>
      rcases p with ⟨i, k⟩
      rw [path_cons]
      cases k <;> simp only [traceEdges, List.map_cons, ↓reduceIte, Bool.false_eq_true]
      · rw [← map_mul, ih]
      · rw [← map_inv, ← map_mul, ih]
  have eq1 := eq w 1
  rw [map_one, slots_path] at eq1
  rw [eq1]
  have nd := List.Nodup.of_map _ nod
  rw [List.nodup_map_iff_inj_on nd] at nod ⊢
  intro k hk j hj h
  apply nod k hk j hj
  have hx : k.2 ∈ A := Finset.mem_image.mpr ⟨k, List.mem_toFinset.mpr hk, rfl⟩
  have hy : j.2 ∈ A := Finset.mem_image.mpr ⟨j, List.mem_toFinset.mpr hj, rfl⟩
  simp only [edge, b, mul_one, Prod.mk.injEq] at h ⊢
  have mem : k.2⁻¹ * j.2 ∈ T := Finset.mem_image.mpr ⟨(k.2,j.2), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hx, hy⟩, h.2⟩, rfl⟩
  have e := v.stable (hc _ mem) j.2
  exact ⟨h.1, by simpa [← mul_assoc] using e⟩

end Consequences

end Orbit
end FiniteCovers.Staggered
end MathlibExt.GroupTheory.OneRelatorPowerResiduallyFiniteKourovka8Problem68Wanted
