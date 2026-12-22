/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Hom.Lattice
public import Mathlib.Order.ModularLattice

/-!
# Distributive and modular lattices: the sublattices `M₃` and `N₅`

`M₃` is the five-element lattice `0 < a, b, c < 1` with `a`, `b`, `c` pairwise incomparable, and
`N₅` the five-element lattice with `0 < a < b < 1` and `0 < c < 1`, where `c` is incomparable to `a`
and `b`. A lattice fails a distributive law exactly when `M₃` or `N₅` embeds into it (Birkhoff), and
it is not modular exactly when `N₅` embeds into it (Dedekind).

## Main results

- `MathlibExt.Order.ForbiddenSublattices.not_distrib_not_modular_iff_embeds`

## Implementation notes

* `M₃` and `N₅` are inductive types with five constructors, ordered by explicit formulas; joins and
  meets of comparable elements are the larger and the smaller one, and those of incomparable
  elements are the top and the bottom. They have no docstrings, and so no pages of their own: the
  theorem's docstring describes them.
* An embedding is an injective lattice homomorphism, a map preserving binary joins and meets but not
  necessarily the bottom or the top, so its image is a sublattice isomorphic to its source.
* For a nonmodular lattice, elements `x ≤ z` and `y` with `(x ⊔ y) ⊓ z ≰ x ⊔ y ⊓ z` give a copy of
  `N₅` with middle elements `x ⊔ y ⊓ z < (x ⊔ y) ⊓ z` and `y`. For a modular lattice that is not
  distributive, Birkhoff's construction gives a copy of `M₃` between
  `d = a ⊓ b ⊔ a ⊓ c ⊔ b ⊓ c` and `e = (a ⊔ b) ⊓ (a ⊔ c) ⊓ (b ⊔ c)`; the joins follow from the meets
  by duality.

## References

* S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, the Millennium Edition,
  Chapter I, Section 3, Theorems 3.5 and 3.6.
  <https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra.pdf>
-/

@[expose] public section

namespace MathlibExt.Order.ForbiddenSublattices

/-! ### The lattices `M₃` and `N₅` -/

-- The five elements of the lattice `M₃`: a bottom, three pairwise incomparable middle elements and
-- a top. It has no docstring, and so no page of its own; `not_distrib_not_modular_iff_embeds`
-- describes it.
@[nolint docBlame]
inductive M₃ | bot | a | b | c | top
  deriving DecidableEq

-- The five elements of the lattice `N₅`: a bottom, a chain `a < b`, an element `c` incomparable to
-- `a` and `b`, and a top. It has no docstring, and so no page of its own;
-- `not_distrib_not_modular_iff_embeds` describes it.
@[nolint docBlame]
inductive N₅ | bot | a | b | c | top
  deriving DecidableEq

namespace M₃

instance : Lattice M₃ where
  le x y := x = bot ∨ y = top ∨ x = y
  lt x y := (x = bot ∨ y = top ∨ x = y) ∧ ¬(y = bot ∨ x = top ∨ y = x)
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  sup x y := if x = bot ∨ y = top ∨ x = y then y else if y = bot ∨ x = top ∨ y = x then x else top
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf x y := if x = bot ∨ y = top ∨ x = y then x else if y = bot ∨ x = top ∨ y = x then y else bot
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

instance : DecidableRel (α := M₃) (· ≤ ·) := fun x y =>
  inferInstanceAs (Decidable (x = bot ∨ y = top ∨ x = y))

private lemma sup_eq (x y : M₃) :
    x ⊔ y = if x = bot ∨ y = top ∨ x = y then y else if y = bot ∨ x = top ∨ y = x then x else top :=
  rfl

private lemma inf_eq (x y : M₃) :
    x ⊓ y = if x = bot ∨ y = top ∨ x = y then x else if y = bot ∨ x = top ∨ y = x then y else bot :=
  rfl

end M₃

namespace N₅

instance : Lattice N₅ where
  le x y := x = bot ∨ y = top ∨ x = y ∨ (x = a ∧ y = b)
  lt x y := (x = bot ∨ y = top ∨ x = y ∨ (x = a ∧ y = b)) ∧
    ¬(y = bot ∨ x = top ∨ y = x ∨ (y = a ∧ x = b))
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  sup x y := if x = bot ∨ y = top ∨ x = y ∨ (x = a ∧ y = b) then y
    else if y = bot ∨ x = top ∨ y = x ∨ (y = a ∧ x = b) then x else top
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf x y := if x = bot ∨ y = top ∨ x = y ∨ (x = a ∧ y = b) then x
    else if y = bot ∨ x = top ∨ y = x ∨ (y = a ∧ x = b) then y else bot
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

instance : DecidableRel (α := N₅) (· ≤ ·) := fun x y =>
  inferInstanceAs (Decidable (x = bot ∨ y = top ∨ x = y ∨ (x = a ∧ y = b)))

private lemma sup_eq (x y : N₅) :
    x ⊔ y = if x = bot ∨ y = top ∨ x = y ∨ (x = a ∧ y = b) then y
      else if y = bot ∨ x = top ∨ y = x ∨ (y = a ∧ x = b) then x else top :=
  rfl

private lemma inf_eq (x y : N₅) :
    x ⊓ y = if x = bot ∨ y = top ∨ x = y ∨ (x = a ∧ y = b) then x
      else if y = bot ∨ x = top ∨ y = x ∨ (y = a ∧ x = b) then y else bot :=
  rfl

end N₅

variable {L : Type*} [Lattice L]

/-! ### Embeddings preserve and reflect the laws -/

-- A lattice homomorphism is monotone.
private lemma hom_mono {A : Type*} [Lattice A] (f : LatticeHom A L) {x y : A} (h : x ≤ y) :
    f x ≤ f y :=
  calc f x ≤ f x ⊔ f y := le_sup_left
    _ = f y := by rw [← map_sup, sup_eq_right.2 h]

-- An injective lattice homomorphism reflects the order.
private lemma le_of_hom_le {A : Type*} [Lattice A] (f : LatticeHom A L)
    (hf : Function.Injective f) {x y : A} (h : f x ≤ f y) : x ≤ y :=
  sup_eq_right.1 (hf (by rw [map_sup, sup_eq_right.2 h]))

-- An injective lattice homomorphism pulls the first distributive law back.
private lemma distrib₁_of_injective {A : Type*} [Lattice A] (f : LatticeHom A L)
    (hf : Function.Injective f) (h : ∀ x y z : L, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) (x y z : A) :
    x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z :=
  hf (by simp only [map_sup, map_inf]; exact h _ _ _)

-- An injective lattice homomorphism pulls the modular law back.
private lemma isModularLattice_of_injective {A : Type*} [Lattice A] (f : LatticeHom A L)
    (hf : Function.Injective f) [IsModularLattice L] : IsModularLattice A :=
  ⟨fun {_} y {_} hxz => le_of_hom_le f hf (by
    simp only [map_sup, map_inf]
    exact IsModularLattice.sup_inf_le_assoc_of_le (f y) (hom_mono f hxz))⟩

-- `M₃` fails the first distributive law.
private lemma m₃_not_distrib₁ : ¬ ∀ x y z : M₃, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z := fun h => by
  have := h .a .b .c
  revert this
  decide

-- `N₅` fails the first distributive law.
private lemma n₅_not_distrib₁ : ¬ ∀ x y z : N₅, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z := fun h => by
  have := h .b .a .c
  revert this
  decide

-- `N₅` is not modular.
private lemma n₅_not_isModularLattice : ¬ IsModularLattice N₅ := fun h => by
  have := h.sup_inf_le_assoc_of_le (x := .a) (z := .b) .c (by decide)
  revert this
  decide

/-! ### Copies of `N₅` and `M₃` -/

-- Elements `p < q` and `r` with `r ⊓ p = r ⊓ q` and `r ⊔ p = r ⊔ q` span a copy of `N₅`.
private lemma exists_n₅ {p q r : L} (hpq : p < q) (hm : r ⊓ p = r ⊓ q) (hj : r ⊔ p = r ⊔ q) :
    ∃ f : LatticeHom N₅ L, Function.Injective f := by
  obtain ⟨o, ho⟩ : ∃ o, r ⊓ p = o := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, r ⊔ p = i := ⟨_, rfl⟩
  have hrq : r ⊓ q = o := hm.symm.trans ho
  have hrq' : r ⊔ q = i := hj.symm.trans hi
  have hop : o ≤ p := ho ▸ inf_le_right
  have hor : o ≤ r := ho ▸ inf_le_left
  have hpi : p ≤ i := hi ▸ le_sup_right
  have hri : r ≤ i := hi ▸ le_sup_left
  have hqi : q ≤ i := hrq' ▸ le_sup_right
  have hoq : o ≤ q := hop.trans hpq.le
  have hoi : o ≤ i := hop.trans hpi
  have hpr : p ⊓ r = o := by rw [inf_comm, ho]
  have hqr : q ⊓ r = o := by rw [inf_comm, hrq]
  have hpr' : p ⊔ r = i := by rw [sup_comm, hi]
  have hqr' : q ⊔ r = i := by rw [sup_comm, hrq']
  have hpq' : p ⊔ q = q := sup_eq_right.2 hpq.le
  have hqp' : q ⊔ p = q := sup_eq_left.2 hpq.le
  have hpq'' : p ⊓ q = p := inf_eq_left.2 hpq.le
  have hqp'' : q ⊓ p = p := inf_eq_right.2 hpq.le
  -- the five elements are distinct
  have h₁ : p ≠ q := hpq.ne
  have h₂ : o ≠ q := (lt_of_le_of_lt hop hpq).ne
  have h₃ : p ≠ i := (lt_of_lt_of_le hpq hqi).ne
  have h₄ : o ≠ i := (lt_of_le_of_lt hop (lt_of_lt_of_le hpq hqi)).ne
  have h₅ : o ≠ p := by
    intro h
    have hir : i = r := by rw [← hi, ← h, sup_eq_left.2 hor]
    exact h₂ (by rw [← hrq, inf_eq_right.2 (hir ▸ hqi)])
  have h₆ : q ≠ i := by
    intro h
    have hor' : o = r := by rw [← hrq, h, inf_eq_left.2 hri]
    exact h₃ (by rw [← hi, ← hor', sup_eq_right.2 hop])
  have h₇ : r ≠ o := by
    intro h
    exact h₃ (by rw [← hi, h, sup_eq_right.2 hop])
  have h₈ : r ≠ i := by
    intro h
    exact h₂ (by rw [← hrq, h, inf_eq_right.2 hqi])
  have h₉ : r ≠ p := by
    intro h
    exact h₃ (by rw [← hi, h, sup_idem])
  have h₁₀ : r ≠ q := by
    intro h
    apply h₁
    calc p = q ⊓ p := hqp''.symm
      _ = o := by rw [← h, ho]
      _ = q := by rw [← hrq, h, inf_idem]
  let g : N₅ → L := fun x => match x with
    | .bot => o | .a => p | .b => q | .c => r | .top => i
  refine ⟨{ toFun := g, map_sup' := fun x y => ?_, map_inf' := fun x y => ?_ }, fun x y hxy => ?_⟩
  · cases x <;> cases y <;>
      simp [N₅.sup_eq, g, hop, hor, hpi, hri, hqi, hoq, hoi, hi, hrq', hpr', hqr', hpq', hqp',
        sup_of_le_left, sup_of_le_right]
  · cases x <;> cases y <;>
      simp [N₅.inf_eq, g, hop, hor, hpi, hri, hqi, hoq, hoi, ho, hrq, hpr, hqr, hpq'', hqp'',
        inf_of_le_left, inf_of_le_right]
  · change g x = g y at hxy
    cases x <;> cases y <;> simp only [g] at hxy <;>
      first
      | rfl
      | exact absurd hxy h₁ | exact absurd hxy.symm h₁ | exact absurd hxy h₂
      | exact absurd hxy.symm h₂ | exact absurd hxy h₃ | exact absurd hxy.symm h₃
      | exact absurd hxy h₄ | exact absurd hxy.symm h₄ | exact absurd hxy h₅
      | exact absurd hxy.symm h₅ | exact absurd hxy h₆ | exact absurd hxy.symm h₆
      | exact absurd hxy h₇ | exact absurd hxy.symm h₇ | exact absurd hxy h₈
      | exact absurd hxy.symm h₈ | exact absurd hxy h₉ | exact absurd hxy.symm h₉
      | exact absurd hxy h₁₀ | exact absurd hxy.symm h₁₀

-- Three elements whose pairwise meets are `o` and whose pairwise joins are `i ≠ o` span a copy of
-- `M₃`.
private lemma exists_m₃ {o i x y z : L} (hxy : x ⊓ y = o) (hxz : x ⊓ z = o) (hyz : y ⊓ z = o)
    (hxy' : x ⊔ y = i) (hxz' : x ⊔ z = i) (hyz' : y ⊔ z = i) (hoi : o ≠ i) :
    ∃ f : LatticeHom M₃ L, Function.Injective f := by
  have hox : o ≤ x := hxy ▸ inf_le_left
  have hoy : o ≤ y := hxy ▸ inf_le_right
  have hoz : o ≤ z := hxz ▸ inf_le_right
  have hxi : x ≤ i := hxy' ▸ le_sup_left
  have hyi : y ≤ i := hxy' ▸ le_sup_right
  have hzi : z ≤ i := hxz' ▸ le_sup_right
  have hoi' : o ≤ i := hox.trans hxi
  have hyx : y ⊓ x = o := by rw [inf_comm, hxy]
  have hzx : z ⊓ x = o := by rw [inf_comm, hxz]
  have hzy : z ⊓ y = o := by rw [inf_comm, hyz]
  have hyx' : y ⊔ x = i := by rw [sup_comm, hxy']
  have hzx' : z ⊔ x = i := by rw [sup_comm, hxz']
  have hzy' : z ⊔ y = i := by rw [sup_comm, hyz']
  -- the five elements are distinct
  have hxy₀ : x ≠ y := fun h => hoi (by rw [← hxy, ← hxy', h, inf_idem, sup_idem])
  have hxz₀ : x ≠ z := fun h => hoi (by rw [← hxz, ← hxz', h, inf_idem, sup_idem])
  have hyz₀ : y ≠ z := fun h => hoi (by rw [← hyz, ← hyz', h, inf_idem, sup_idem])
  have hxo : x ≠ o := fun h => hoi (by
    rw [← hyz, ← sup_eq_right.2 hoy, ← sup_eq_right.2 hoz, ← h, hxy', hxz', inf_idem])
  have hyo : y ≠ o := fun h => hoi (by
    rw [← hxz, ← sup_eq_right.2 hox, ← sup_eq_right.2 hoz, ← h, hyx', hyz', inf_idem])
  have hzo : z ≠ o := fun h => hoi (by
    rw [← hxy, ← sup_eq_right.2 hox, ← sup_eq_right.2 hoy, ← h, hzx', hzy', inf_idem])
  have hxi₀ : x ≠ i := fun h => hoi (by
    rw [← hyz', ← inf_eq_right.2 hyi, ← inf_eq_right.2 hzi, ← h, hxy, hxz, sup_idem])
  have hyi₀ : y ≠ i := fun h => hoi (by
    rw [← hxz', ← inf_eq_right.2 hxi, ← inf_eq_right.2 hzi, ← h, hyx, hyz, sup_idem])
  have hzi₀ : z ≠ i := fun h => hoi (by
    rw [← hxy', ← inf_eq_right.2 hxi, ← inf_eq_right.2 hyi, ← h, hzx, hzy, sup_idem])
  let g : M₃ → L := fun w => match w with
    | .bot => o | .a => x | .b => y | .c => z | .top => i
  refine ⟨{ toFun := g, map_sup' := fun u v => ?_, map_inf' := fun u v => ?_ }, fun u v huv => ?_⟩
  · cases u <;> cases v <;>
      simp [M₃.sup_eq, g, hox, hoy, hoz, hxi, hyi, hzi, hoi', hxy', hxz', hyz', hyx', hzx', hzy',
        sup_of_le_left, sup_of_le_right]
  · cases u <;> cases v <;>
      simp [M₃.inf_eq, g, hox, hoy, hoz, hxi, hyi, hzi, hoi', hxy, hxz, hyz, hyx, hzx, hzy,
        inf_of_le_left, inf_of_le_right]
  · change g u = g v at huv
    cases u <;> cases v <;> simp only [g] at huv <;>
      first
      | rfl
      | exact absurd huv hoi | exact absurd huv.symm hoi | exact absurd huv hxy₀
      | exact absurd huv.symm hxy₀ | exact absurd huv hxz₀ | exact absurd huv.symm hxz₀
      | exact absurd huv hyz₀ | exact absurd huv.symm hyz₀ | exact absurd huv hxo
      | exact absurd huv.symm hxo | exact absurd huv hyo | exact absurd huv.symm hyo
      | exact absurd huv hzo | exact absurd huv.symm hzo | exact absurd huv hxi₀
      | exact absurd huv.symm hxi₀ | exact absurd huv hyi₀ | exact absurd huv.symm hyi₀
      | exact absurd huv hzi₀ | exact absurd huv.symm hzi₀

/-! ### Birkhoff's construction -/

-- In a modular lattice, with `d = a ⊓ b ⊔ a ⊓ c ⊔ b ⊓ c` and `e = (a ⊔ b) ⊓ (a ⊔ c) ⊓ (b ⊔ c)`,
-- the elements `a ⊓ e ⊔ d` and `b ⊓ e ⊔ d` meet in `d`.
private lemma birkhoff_inf [IsModularLattice L] {d e : L} (a b c : L)
    (hd : d = a ⊓ b ⊔ a ⊓ c ⊔ b ⊓ c) (he : e = (a ⊔ b) ⊓ (a ⊔ c) ⊓ (b ⊔ c)) :
    (a ⊓ e ⊔ d) ⊓ (b ⊓ e ⊔ d) = d := by
  have hac : a ⊓ c ≤ d := by rw [hd]; exact le_sup_right.trans le_sup_left
  have hba : b ⊓ a ≤ d := by rw [hd, inf_comm b a]; exact le_sup_left.trans le_sup_left
  have hde : d ≤ e := by
    rw [hd, he]
    simp only [sup_le_iff, le_inf_iff]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩ <;>
      first
      | exact inf_le_left.trans le_sup_left | exact inf_le_left.trans le_sup_right
      | exact inf_le_right.trans le_sup_left | exact inf_le_right.trans le_sup_right
  have hae : a ⊓ e = a ⊓ (b ⊔ c) := by rw [he]; simp only [← inf_assoc, inf_sup_self]
  have hbd : b ⊔ d = b ⊔ a ⊓ c := by
    rw [hd]
    refine le_antisymm (sup_le le_sup_left (sup_le (sup_le ?_ le_sup_right) ?_))
      (sup_le le_sup_left ((le_sup_right.trans le_sup_left).trans le_sup_right))
    · exact inf_le_right.trans le_sup_left
    · exact inf_le_left.trans le_sup_left
  calc (a ⊓ e ⊔ d) ⊓ (b ⊓ e ⊔ d)
      = d ⊔ a ⊓ e ⊓ (b ⊓ e ⊔ d) := by
        rw [sup_comm (a ⊓ e), sup_inf_assoc_of_le _ le_sup_right]
    _ = d ⊔ a ⊓ e ⊓ ((d ⊔ b) ⊓ e) := by rw [sup_comm (b ⊓ e) d, ← sup_inf_assoc_of_le b hde]
    _ = d ⊔ a ⊓ e ⊓ (b ⊔ d) := by
        rw [inf_comm (d ⊔ b) e, ← inf_assoc, inf_assoc a e e, inf_idem, sup_comm d b]
    _ = d ⊔ a ⊓ ((b ⊔ a ⊓ c) ⊓ (b ⊔ c)) := by
        rw [hae, hbd, inf_assoc, inf_comm (b ⊔ c)]
    _ = d ⊔ a ⊓ (b ⊔ a ⊓ c) := by
        rw [sup_inf_assoc_of_le (a ⊓ c) (le_sup_left : b ≤ b ⊔ c),
          inf_eq_left.2 (inf_le_right.trans le_sup_right : a ⊓ c ≤ b ⊔ c)]
    _ = d ⊔ (a ⊓ c ⊔ b ⊓ a) := by
        rw [inf_comm a (b ⊔ a ⊓ c), sup_comm b (a ⊓ c), sup_inf_assoc_of_le b inf_le_left]
    _ = d := sup_eq_left.2 (sup_le hac hba)

-- The dual statement: `(a ⊔ d) ⊓ e` and `(b ⊔ d) ⊓ e` join to `e`.
private lemma birkhoff_sup [IsModularLattice L] {d e : L} (a b c : L)
    (hd : d = a ⊓ b ⊔ a ⊓ c ⊔ b ⊓ c) (he : e = (a ⊔ b) ⊓ (a ⊔ c) ⊓ (b ⊔ c)) :
    (a ⊔ d) ⊓ e ⊔ (b ⊔ d) ⊓ e = e :=
  birkhoff_inf (L := Lᵒᵈ) (d := e) (e := d) a b c he hd

-- In a modular lattice in which `a ⊓ (b ⊔ c) ≠ a ⊓ b ⊔ a ⊓ c`, Birkhoff's elements span a copy of
-- `M₃`.
private lemma exists_m₃_of_modular [IsModularLattice L] {a b c : L}
    (hne : a ⊓ (b ⊔ c) ≠ a ⊓ b ⊔ a ⊓ c) : ∃ f : LatticeHom M₃ L, Function.Injective f := by
  obtain ⟨d, hd⟩ : ∃ d, d = a ⊓ b ⊔ a ⊓ c ⊔ b ⊓ c := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = (a ⊔ b) ⊓ (a ⊔ c) ⊓ (b ⊔ c) := ⟨_, rfl⟩
  -- the permuted forms of `d` and `e`
  have hd₁ : d = a ⊓ c ⊔ a ⊓ b ⊔ c ⊓ b := by rw [hd]; ac_rfl
  have he₁ : e = (a ⊔ c) ⊓ (a ⊔ b) ⊓ (c ⊔ b) := by rw [he]; ac_rfl
  have hd₂ : d = b ⊓ c ⊔ b ⊓ a ⊔ c ⊓ a := by rw [hd]; ac_rfl
  have he₂ : e = (b ⊔ c) ⊓ (b ⊔ a) ⊓ (c ⊔ a) := by rw [he]; ac_rfl
  have hde : d ≤ e := by
    rw [hd, he]
    simp only [sup_le_iff, le_inf_iff]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩ <;>
      first
      | exact inf_le_left.trans le_sup_left | exact inf_le_left.trans le_sup_right
      | exact inf_le_right.trans le_sup_left | exact inf_le_right.trans le_sup_right
  -- `d < e`
  have hae : a ⊓ e = a ⊓ (b ⊔ c) := by rw [he]; simp only [← inf_assoc, inf_sup_self]
  have had : a ⊓ d = a ⊓ b ⊔ a ⊓ c := by
    have hw : a ⊓ b ⊔ a ⊓ c ≤ a := sup_le inf_le_left inf_le_left
    have hbca : b ⊓ c ⊓ a ≤ a ⊓ b ⊔ a ⊓ c :=
      (le_inf inf_le_right (inf_le_left.trans inf_le_left)).trans le_sup_left
    rw [hd, inf_comm a (a ⊓ b ⊔ a ⊓ c ⊔ b ⊓ c), sup_inf_assoc_of_le (b ⊓ c) hw,
      sup_eq_left.2 hbca]
  have hde' : d ≠ e := fun h => hne (by rw [← hae, ← had, h])
  -- the joins, from the dual statement
  have hx : ∀ u : L, u ⊓ e ⊔ d = (u ⊔ d) ⊓ e := fun u => by
    rw [sup_comm, ← sup_inf_assoc_of_le u hde, sup_comm]
  refine exists_m₃ (o := d) (i := e) (birkhoff_inf a b c hd he) (birkhoff_inf a c b hd₁ he₁)
    (birkhoff_inf b c a hd₂ he₂) ?_ ?_ ?_ hde'
  · rw [hx, hx]; exact birkhoff_sup a b c hd he
  · rw [hx, hx]; exact birkhoff_sup a c b hd₁ he₁
  · rw [hx, hx]; exact birkhoff_sup b c a hd₂ he₂

/-! ### The theorem -/

/-- **A lattice is distributive exactly when it has no sublattice $M_3$ or $N_5$.** Let $M_3$ be
the five-element lattice $\{0, a, b, c, 1\}$ in which $a$, $b$, $c$ are pairwise incomparable, with
$x \wedge y = 0$ and $x \vee y = 1$ for any two distinct $x, y \in \{a, b, c\}$, and let $N_5$ be
the five-element lattice $\{0, a, b, c, 1\}$ with $0 < a < b < 1$ and $0 < c < 1$, where $c$ is
incomparable to $a$ and to $b$, and $a \wedge c = b \wedge c = 0$ and $a \vee c = b \vee c = 1$.
A lattice $K$ embeds into a lattice $L$ when some injective map $K \to L$ preserves binary joins and
meets; such an image is a sublattice of $L$ isomorphic to $K$. For every lattice $L$:

1. $x \wedge (y \vee z) \ne (x \wedge y) \vee (x \wedge z)$ for some $x, y, z \in L$ if and only if
   $M_3$ or $N_5$ embeds into $L$;
2. $x \vee (y \wedge z) \ne (x \vee y) \wedge (x \vee z)$ for some $x, y, z \in L$ if and only if
   $M_3$ or $N_5$ embeds into $L$;
3. $L$ is not modular, that is, $(x \vee y) \wedge z \not\le x \vee (y \wedge z)$ for some
   $x, y, z \in L$ with $x \le z$, if and only if $N_5$ embeds into $L$.

Source: S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, the Millennium Edition,
Chapter I, Section 3, Theorem 3.6 (Birkhoff) for items 1 and 2 and Theorem 3.5 (Dedekind) for
item 3, which are stated there with $M_5$ for $M_3$, with a lattice called distributive when it
satisfies either of the two distributive laws of items 1 and 2 (Definition 3.1 and Theorem 3.2),
with the modular law $x \le y \Rightarrow x \vee (y \wedge z) = y \wedge (x \vee z)$
(Definition 3.3), and with embedding into $L$ meaning isomorphism to a sublattice of $L$
(Definition 2.5), <https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra.pdf>. -/
theorem not_distrib_not_modular_iff_embeds (L : Type*) [Lattice L] :
    ((¬ ∀ x y z : L, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) ↔
        (∃ f : LatticeHom M₃ L, Function.Injective f) ∨
          ∃ f : LatticeHom N₅ L, Function.Injective f) ∧
      ((¬ ∀ x y z : L, x ⊔ y ⊓ z = (x ⊔ y) ⊓ (x ⊔ z)) ↔
        (∃ f : LatticeHom M₃ L, Function.Injective f) ∨
          ∃ f : LatticeHom N₅ L, Function.Injective f) ∧
      (¬ IsModularLattice L ↔ ∃ f : LatticeHom N₅ L, Function.Injective f) := by
  -- Dedekind's theorem
  have dedekind : ¬ IsModularLattice L ↔ ∃ f : LatticeHom N₅ L, Function.Injective f := by
    constructor
    · intro hnm
      obtain ⟨x, y, z, hxz, hnot⟩ : ∃ x y z : L, x ≤ z ∧ ¬ (x ⊔ y) ⊓ z ≤ x ⊔ y ⊓ z := by
        by_contra! h
        exact hnm ⟨fun {x} y {z} hxz => h x y z hxz⟩
      have hle : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z :=
        sup_le (le_inf le_sup_left hxz) (le_inf (inf_le_left.trans le_sup_right) inf_le_right)
      have hm₁ : y ⊓ ((x ⊔ y) ⊓ z) = y ⊓ z := by
        rw [← inf_assoc, inf_eq_left.2 (le_sup_right : y ≤ x ⊔ y)]
      have hm : y ⊓ (x ⊔ y ⊓ z) = y ⊓ ((x ⊔ y) ⊓ z) := by
        refine le_antisymm (inf_le_inf_left y hle) ?_
        rw [hm₁]
        exact le_inf inf_le_left le_sup_right
      have hj₁ : y ⊔ (x ⊔ y ⊓ z) = y ⊔ x := by
        rw [sup_comm x, ← sup_assoc, sup_eq_left.2 (inf_le_left : y ⊓ z ≤ y)]
      have hj : y ⊔ (x ⊔ y ⊓ z) = y ⊔ (x ⊔ y) ⊓ z := by
        refine le_antisymm (sup_le_sup_left hle y) ?_
        rw [hj₁]
        exact sup_le le_sup_left (inf_le_left.trans (sup_le le_sup_right le_sup_left))
      exact exists_n₅ (lt_of_le_not_ge hle hnot) hm hj
    · rintro ⟨f, hf⟩ hm
      exact n₅_not_isModularLattice (isModularLattice_of_injective f hf)
  -- the two distributive laws hold together
  have d₁₂ : (∀ x y z : L, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) ↔
      ∀ x y z : L, x ⊔ y ⊓ z = (x ⊔ y) ⊓ (x ⊔ z) := by
    constructor
    · intro h
      let _ : DistribLattice L := DistribLattice.ofInfSupLe fun a b c => (h a b c).le
      exact sup_inf_left
    · intro h
      let _ : DistribLattice L := { ‹Lattice L› with le_sup_inf := fun a b c => (h a b c).ge }
      exact inf_sup_left
  -- Birkhoff's theorem
  have birkhoff : (¬ ∀ x y z : L, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) ↔
      (∃ f : LatticeHom M₃ L, Function.Injective f) ∨
        ∃ f : LatticeHom N₅ L, Function.Injective f := by
    constructor
    · intro hnd
      by_cases hmod : IsModularLattice L
      · obtain ⟨a, b, c, hne⟩ : ∃ a b c : L, a ⊓ (b ⊔ c) ≠ a ⊓ b ⊔ a ⊓ c := by
          by_contra! h
          exact hnd h
        exact Or.inl (exists_m₃_of_modular hne)
      · exact Or.inr (dedekind.1 hmod)
    · rintro (⟨f, hf⟩ | ⟨f, hf⟩) h
      · exact m₃_not_distrib₁ (distrib₁_of_injective f hf h)
      · exact n₅_not_distrib₁ (distrib₁_of_injective f hf h)
  exact ⟨birkhoff, by rw [← d₁₂]; exact birkhoff, dedekind⟩

end MathlibExt.Order.ForbiddenSublattices
