/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose

/-!
# Extending translations between two colored grids

Each state has two distinguished tracks. To extend an affine identification of the
tracks we first send the remaining orbits into spare copies carrying their entire
color profiles. We then combine the injections in the two directions on an invariant
partition. The resulting permutation intertwines translations everywhere.
-/

noncomputable section

namespace MathlibExt.GroupTheory.OrderableWordProblem

section

variable {X Y T : Type*}

private theorem equivariant (a : T → Equiv.Perm X) (b : T → Equiv.Perm Y)
    (c : X → Bool) (d : Y → Bool)
    (f : X → Y) (g : Y → X) (hf : Function.Injective f) (hg : Function.Injective g)
    (fc : ∀ x, d (f x) = c x) (gc : ∀ y, c (g y) = d y)
    (fa : ∀ t x, f (a t x) = b t (f x)) (gb : ∀ t y, g (b t y) = a t (g y)) :
    ∃ e : X ≃ Y, (∀ x, d (e x) = c x) ∧ (∀ t x, e (a t x) = b t (e x)) ∧
      ∀ x, g (f x) = x → e x = f x := by
  classical
  let s : ℕ → Set X := Nat.rec (Set.range g)ᶜ fun _ u => g '' (f '' u)
  let U := ⋃ n, s n
  have hu (x : X) : x ∉ U → ∃ y, g y = x := by
    intro h
    by_contra hn
    exact h (Set.mem_iUnion.mpr ⟨0, show x ∈ (Set.range g)ᶜ from hn⟩)
  have stable (t : T) (x : X) : a t x ∈ U ↔ x ∈ U := by
    have hs (n : ℕ) : ∀ x, a t x ∈ s n ↔ x ∈ s n := by
      induction n with
      | zero =>
        intro z
        change (¬∃ y, g y = a t z) ↔ ¬∃ y, g y = z
        apply not_congr
        constructor
        · rintro ⟨y, hy⟩
          refine ⟨(b t).symm y, (a t).injective ?_⟩
          rw [← gb, Equiv.apply_symm_apply, hy]
        · rintro ⟨y, rfl⟩; exact ⟨b t y, gb _ _⟩
      | succ n ih =>
        intro z
        change a t z ∈ g '' (f '' s n) ↔ z ∈ g '' (f '' s n)
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
          refine ⟨_, ⟨(a t).symm w, (ih _).mp (by simpa using hw), rfl⟩, (a t).injective ?_⟩
          rw [← gb, ← fa, Equiv.apply_symm_apply, h]
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          exact ⟨_, ⟨a t w, (ih w).mpr hw, rfl⟩, by rw [fa, gb]⟩
    simp only [U, Set.mem_iUnion, hs]
  let e (x : X) := if h : x ∈ U then f x else (hu x h).choose
  have el (x) (h : x ∈ U) : e x = f x := dite_eq_left h
  have er (x) (h : x ∉ U) : g (e x) = x := by
    simp only [e, dite_eq_right h]
    exact (hu x h).choose_spec
  have eq (y : Y) : g y ∈ U ↔ ∃ x ∈ U, f x = y := by
    constructor
    · intro h
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
      cases n with
      | zero => exact (show g y ∉ Set.range g from hn) ⟨y, rfl⟩ |>.elim
      | succ n =>
        obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := (show g y ∈ g '' (f '' s n) from hn)
        exact ⟨x, Set.mem_iUnion.mpr ⟨n, hx⟩, hg he⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨n + 1, ⟨_, ⟨x, hn, rfl⟩, rfl⟩⟩
  have hi : Function.Injective e := by
    have he (x : X) : g (e x) ∈ U ↔ x ∈ U := by
      by_cases h : x ∈ U
      · exact iff_of_true ((eq _).mpr ⟨x, h, (el _ h).symm⟩) h
      · rw [er x h]
    intro x y h
    have hh : x ∈ U ↔ y ∈ U := by rw [← he x, ← he y, h]
    by_cases hx : x ∈ U
    · exact hf ((el x hx).symm.trans (h.trans (el y (hh.mp hx))))
    · exact (er x hx).symm.trans ((congrArg g h).trans (er y (mt hh.mpr hx)))
  have hj : Function.Surjective e := by
    intro y
    by_cases h : g y ∈ U
    · obtain ⟨x, hx, rfl⟩ := (eq y).mp h
      exact ⟨x, el _ hx⟩
    · exact ⟨g y, hg (er _ h)⟩
  refine ⟨Equiv.ofBijective e ⟨hi, hj⟩, ?_, ?_, ?_⟩
  · intro x
    change d (e x) = c x
    by_cases h : x ∈ U
    · rw [el _ h, fc]
    · rw [← gc, er _ h]
  · intro t x
    change e (a t x) = b t (e x)
    by_cases h : x ∈ U
    · rw [el _ ((stable t x).mpr h), el _ h, fa]
    · apply hg
      rw [er _ (mt (stable t x).mp h), gb, er _ h]
  · intro x hx
    by_cases h : x ∈ U
    · exact el _ h
    · exact hg ((er _ h).trans hx.symm)

end

section

variable {V S U : Type} [AddCommGroup V] [AddCommGroup U]

/-- State, stack of spare color profiles with their orbit roots, and address. -/
public abbrev Grid (V S : Type) := S × List (V × (V → Bool)) × V

/-- Read the top profile at the current address, falling back to the base color. -/
@[expose] public def tint (base : S → V → Bool) (x : Grid V S) : Bool := match x.2.1 with
  | [] => base x.1 x.2.2
  | (_, c) :: _ => c x.2.2

/-- Translate the address in the additive commutative group by `v`, keeping the
state and profiles fixed. -/
@[expose] public def shift (v : V) : Equiv.Perm (Grid V S) where
  toFun x := (x.1, x.2.1, x.2.2 + v)
  invFun x := (x.1, x.2.1, x.2.2 - v)
  left_inv x := by simp
  right_inv x := by simp

private def esc (base : S → V → Bool) (h k : U →+ V) (b : V → U) (x : Grid V S) : Grid V S :=
  let o := x.2.2 - h (b x.2.2)
  let c := Function.extend k (fun u => tint base (x.1, x.2.1, o + h u)) (fun _ => false)
  (x.1, (o, c) :: x.2.1, k (b x.2.2))

private lemma esc_facts (base : S → V → Bool) (h k : U →+ V) (b : V → U)
    (hb : ∀ v u, b (v + h u) = b v + u) (hk : Function.Injective k) :
    Function.Injective (esc base h k b) ∧
    (∀ x, tint base (esc base h k b x) = tint base x) ∧
    ∀ t x, esc base h k b (shift (h t) x) = shift (k t) (esc base h k b x) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, l, v⟩ ⟨s', l', v'⟩ he
    simp only [esc, Prod.mk.injEq, List.cons.injEq] at he
    obtain ⟨rfl, ⟨⟨ho, _⟩, rfl⟩, hv⟩ := he
    have hbv := hk hv
    rw [hbv] at ho
    rw [sub_left_inj.mp ho]
  · rintro ⟨s, l, v⟩
    change Function.extend (⇑k) (fun u => tint base (s, l, v - h (b v) + h u))
      (fun _ => false) (k (b v)) = _
    rw [hk.extend_apply, sub_add_cancel]
  · rintro t ⟨s, l, v⟩
    have he : v + h t - h (b (v + h t)) = v - h (b v) := by rw [hb, map_add]; abel
    simp only [esc, shift, Equiv.coe_fn_mk, he]
    rw [hb, map_add]

-- This coordinate is equivariant. It need not be additive.
private lemma coord (h : U →+ V) (hh : Function.Injective h) :
    ∃ b : V → U, ∀ v u, b (v + h u) = b v + u := by
  classical
  let r (v : V) := (QuotientAddGroup.mk v : V ⧸ h.range).out
  have he (v) : v - r v ∈ h.range := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, sub_eq_zero]
    exact (Quotient.out_eq _).symm
  choose b hb using (show ∀ v, ∃ u, h u = v - r v from he)
  refine ⟨b, fun v u => hh ?_⟩
  have hr : r (v + h u) = r v := by
    unfold r
    have hu : (QuotientAddGroup.mk (h u) : V ⧸ h.range) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨u, rfl⟩
    rw [QuotientAddGroup.mk_add, hu, add_zero]
  rw [map_add, hb, hb, hr]; abel

-- Place each orbit outside the prescribed tracks in a fresh copy.
private theorem patch (c : S → V → Bool) (h k : U →+ V)
    (hh : Function.Injective h) (hk : Function.Injective k)
    (p q : Bool × U → Grid V S) (hp : Function.Injective p) (hq : Function.Injective q)
    (hq0 : ∀ z, (q z).2.1 = [])
    (hc : ∀ z, tint c (p z) = tint c (q z))
    (pa : ∀ z t, shift (h t) (p z) = p (z.1, z.2 + t))
    (qb : ∀ z t, shift (k t) (q z) = q (z.1, z.2 + t)) :
    ∃ f : Grid V S → Grid V S, Function.Injective f ∧
      (∀ x, tint c (f x) = tint c x) ∧ (∀ t x, f (shift (h t) x) = shift (k t) (f x)) ∧
      ∀ z, f (p z) = q z := by
  classical
  obtain ⟨b, hb⟩ := coord h hh
  obtain ⟨ei, ec, ea⟩ := esc_facts c h k b hb hk
  let f := fun x => if he : x ∈ Set.range p then q he.choose else esc c h k b x
  have yes (z) : f (p z) = q z := by
    have hv : p z ∈ Set.range p := ⟨z, rfl⟩
    simp only [f, dite_eq_left hv, hp hv.choose_spec]
  have no (x) (hx : x ∉ Set.range p) : f x = esc c h k b x := by simp only [f, dite_eq_right hx]
  have dis (z) (x) : q z ≠ esc c h k b x := by
    intro e
    have hm := congrArg (fun t : Grid V S => t.2.1) e
    simp [hq0, esc] at hm
  refine ⟨f, ?_, ?_, ?_, yes⟩
  · intro x y e
    by_cases hx : x ∈ Set.range p
    · obtain ⟨z, rfl⟩ := hx
      rw [yes] at e
      by_cases hy : y ∈ Set.range p
      · obtain ⟨w, rfl⟩ := hy
        rw [yes] at e
        exact congrArg p (hq e)
      · rw [no _ hy] at e; exact (dis z _ e).elim
    · rw [no _ hx] at e
      by_cases hy : y ∈ Set.range p
      · obtain ⟨w, rfl⟩ := hy
        rw [yes] at e
        exact (dis w _ e.symm).elim
      · rw [no _ hy] at e; exact ei e
  · intro x
    by_cases hx : x ∈ Set.range p
    · obtain ⟨z, rfl⟩ := hx; rw [yes, hc]
    · rw [no _ hx, ec]
  · intro t x
    by_cases hx : x ∈ Set.range p
    · obtain ⟨z, rfl⟩ := hx; rw [pa, yes, yes, qb]
    · have hn : shift (h t) x ∉ Set.range p := by
        rintro ⟨z, hz⟩
        apply hx
        refine ⟨(z.1, z.2 - t), (shift (h t)).injective ?_⟩
        rw [pa, sub_add_cancel]
        exact hz
      rw [no _ hn, no _ hx, ea]

private def points (s : Bool → S) (u : V) (h : U →+ V) (z : Bool × U) : Grid V S :=
  (s z.1, [], u + h z.2)

private lemma inj_points {s : Bool → S} {h : U →+ V} (u : V) (hs : Function.Injective s)
    (hh : Function.Injective h) : Function.Injective (points s u h) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ e
  simp only [points, Prod.mk.injEq, true_and, add_right_inj] at e
  exact Prod.ext (hs e.1) (hh e.2)

private lemma act_points (s : Bool → S) (u : V) (h : U →+ V) (z : Bool × U) (t : U) :
    shift (h t) (points s u h z) = points s u h (z.1, z.2 + t) := by
  simp [points, shift, add_assoc]

private theorem implement (c : S → V → Bool) (h k : U →+ V) (s s' : Bool → S) (u v : V)
    (hh : Function.Injective h) (hk : Function.Injective k)
    (hs : Function.Injective s) (hs' : Function.Injective s')
    (hc : ∀ i z, c (s i) (u + h z) = c (s' i) (v + k z)) :
    ∃ e : Equiv.Perm (Grid V S), (∀ x, tint c (e x) = tint c x) ∧
      (∀ t x, e (shift (h t) x) = shift (k t) (e x)) ∧
      ∀ i, e (s i, [], u) = (s' i, [], v) := by
  have hp := inj_points u hs hh
  have hq := inj_points v hs' hk
  obtain ⟨f, hf, fc, fa, fp⟩ := patch c h k hh hk _ _ hp hq (fun _ => rfl)
    (fun z => hc z.1 z.2) (act_points _ _ _) (act_points _ _ _)
  obtain ⟨g, hg, gc, gb, gq⟩ := patch c k h hk hh _ _ hq hp (fun _ => rfl)
    (fun z => (hc z.1 z.2).symm) (act_points _ _ _) (act_points _ _ _)
  obtain ⟨e, ec, ea, ee⟩ := equivariant (fun t => shift (h t)) (fun t => shift (k t))
    (tint c) (tint c) f g hf hg fc gc fa gb
  refine ⟨e, ec, ea, fun i => ?_⟩
  have hr := (ee (points s u h (i, 0)) (by rw [fp, gq])).trans (fp (i, 0))
  simpa [points] using hr

end

variable {V Q U : Type}

/-- A grid with two tracks per state. -/
public abbrev World (Q V : Type) := Grid V (Q × Bool)

/-- Only the true track carries the given mark. -/
@[expose] public def flag (m : Q → V → Bool) (s : Q × Bool) (v : V) := s.2 && m s.1 v

private def loc (q : Q) (v : V) (b : Bool) : World Q V := ((q, b), [], v)

/-- Swap the two base points at state `q` and address `v`. -/
public def lamp (q : Q) (v : V) : Equiv.Perm (World Q V) := by
  classical
  exact Equiv.swap (loc q v false) (loc q v true)

/-- A lamp preserves all colors exactly when its address is unmarked. -/
public lemma lamp_preserves_iff (m : Q → V → Bool) (q : Q) (v : V) :
    (∀ x, tint (flag m) (lamp q v x) = tint (flag m) x) ↔ m q v = false := by
  classical
  constructor
  · intro h
    have h0 := h (loc q v false)
    simpa [lamp, loc, tint, flag] using h0
  · intro h x
    simp only [lamp, Equiv.swap_apply_def]
    split_ifs <;> subst_vars <;> simp [loc, tint, flag, h]

private lemma conj (e : Equiv.Perm (World Q V)) (q q' : Q) (v v' : V)
    (h : ∀ b, e (loc q v b) = loc q' v' b) : e * lamp q v * e⁻¹ = lamp q' v' := by
  classical
  rw [lamp, ← Equiv.swap_apply_apply, h, h]
  rfl

variable [AddCommGroup V] [AddCommGroup U]

/-- Translation by `v` in an additive commutative group conjugates the lamp at zero to
the lamp at `v` in the same state. -/
public lemma shift_conj_lamp (q : Q) (v : V) :
    shift v * lamp q 0 * (shift v)⁻¹ = lamp q v :=
  conj _ _ _ _ _ (by intro b; simp [shift, loc])

/-- Let `h k : U →+ V` be injections of additive commutative groups. If the marks at
`(q, u + h t)` and `(q', v + k t)` agree for every `t`, a color-preserving permutation
conjugates translation by `h t` to translation by `k t` for every `t`, and the lamp at
`(q, u)` to the lamp at `(q', v)`. -/
public lemma exists_chart_permutation (m : Q → V → Bool) (q q' : Q) (u v : V)
    (h k : U →+ V) (hh : Function.Injective h) (hk : Function.Injective k)
    (hm : ∀ t, m q (u + h t) = m q' (v + k t)) :
    ∃ e : Equiv.Perm (World Q V), (∀ x, tint (flag m) (e x) = tint (flag m) x) ∧
      (∀ t, e * shift (h t) * e⁻¹ = shift (k t)) ∧
      e * lamp q u * e⁻¹ = lamp q' v := by
  obtain ⟨e, hc, hs, hl⟩ := implement (flag m) h k (Prod.mk q) (Prod.mk q') u v hh hk
    (by intro i j hij; exact congrArg Prod.snd hij) (by intro i j hij; exact congrArg Prod.snd hij)
    (by intro i t; simp only [flag, hm])
  refine ⟨e, hc, fun t => ?_, conj _ _ _ _ _ hl⟩
  rw [mul_inv_eq_iff_eq_mul]
  apply Equiv.ext
  exact hs t

end MathlibExt.GroupTheory.OrderableWordProblem
