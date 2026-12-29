/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.Congruences.WordQuotientVarieties

/-!
# Finite algebras and their word presentations

The algebraic side does not depend on a choice of generators. A division is a surjective
morphism from a subalgebra of a finite product; the subalgebra is specified by morphisms that
jointly reflect order. Comparing finite word presentations tests exactly this division.
-/

@[expose] public section

namespace Cslib.Language.Varieties

/-- A finite semigroup with a stable partial order. If `s` is true it has a specified two-sided
identity (so is a monoid); if `b` is true its order is equality (so it is unordered).

Sources: J.-É. Pin, “Syntactic semigroups”, §§2.2, 4.2. -/
structure FiniteAlgebra (s b : Bool) where
  /-- The underlying set of elements.

Sources: J.-É. Pin, “Syntactic semigroups”, §2.2. -/
  Carrier : Type
  /-- The underlying set is finite, without a nonemptiness restriction on semigroups.

Sources: J.-É. Pin, “Syntactic semigroups”, §§2.2, 4. -/
  [finiteCarrier : Finite Carrier]
  /-- The associative multiplication on the carrier.

Sources: J.-É. Pin, “Syntactic semigroups”, §2.2. -/
  [semigroup : Semigroup Carrier]
  /-- The partial order on the carrier.

Sources: J.-É. Pin, “Syntactic semigroups”, §2.2. -/
  [order : PartialOrder Carrier]
  /-- Multiplying two pairs of comparable elements preserves comparison.

Sources: J.-É. Pin, “Syntactic semigroups”, §2.2. -/
  stable : ∀ {x y z w : Carrier}, x ≤ y → z ≤ w → x * z ≤ y * w
  /-- The identity element in the monoid case; no element is specified in the semigroup case.

Sources: J.-É. Pin, “Syntactic semigroups”, §2.2. -/
  unit : s = true → Carrier
  /-- When `s` is true the specified identity is a left identity on every element.

Sources: J.-É. Pin, “Syntactic semigroups”, §2.2. -/
  unit_mul : ∀ (hs : s = true) (x : Carrier), unit hs * x = x
  /-- When `s` is true the specified identity is a right identity on every element.

Sources: J.-É. Pin, “Syntactic semigroups”, §2.2. -/
  mul_unit : ∀ (hs : s = true) (x : Carrier), x * unit hs = x
  /-- In the unordered case every comparison is an equality.

Sources: J.-É. Pin, “Syntactic semigroups”, §3.1. -/
  eq_of_discrete : b = true → ∀ {x y : Carrier}, x ≤ y → x = y

attribute [instance] FiniteAlgebra.finiteCarrier FiniteAlgebra.semigroup FiniteAlgebra.order

/-- A morphism of the indicated finite algebras preserves multiplication, preserves the unit
when present, and preserves the order (vacuously so for equality orders).

Sources: J.-É. Pin, “Syntactic semigroups”, §2.3. -/
def IsMorphism {s b : Bool} (M N : FiniteAlgebra s b) (f : M.Carrier → N.Carrier) : Prop :=
  (∀ x y, f (x * y) = f x * f y) ∧ (∀ h : s = true, f (M.unit h) = N.unit h) ∧ Monotone f

/-- A pseudovariety contains every divisor of a finite product of its members. Here the
morphisms `f i` exhibit `B` as an ordered subalgebra of the product: their tuple preserves
and reflects order, hence is injective. The morphism `e` exhibits `T` as a quotient of `B`.
An empty index set is allowed, so the empty product is included. Boolean flags pick monoids
or semigroups and ordinary or ordered algebras.

Sources: J.-É. Pin, “Syntactic semigroups”, §§2.3, 4. -/
def IsFiniteVariety {s b : Bool} (P : Set (FiniteAlgebra s b)) : Prop :=
  ∀ (T B : FiniteAlgebra s b) (I : Type) [Finite I] (U : I → FiniteAlgebra s b),
    (∀ i, U i ∈ P) → ∀ e : B.Carrier → T.Carrier, IsMorphism B T e → Function.Surjective e →
    ∀ f : (i : I) → B.Carrier → (U i).Carrier, (∀ i, IsMorphism B (U i) (f i)) →
    (∀ x y, (∀ i, f i x ≤ f i y) → x ≤ y) → T ∈ P

/-- Concatenate two words from the same domain; when that domain excludes the empty word,
the concatenation remains nonempty.

Sources: J.-É. Pin, “Syntactic semigroups”, §2.5. -/
def joinWord {s : Bool} {A : Type} (x y : Word s A) : Word s A :=
  ⟨x.val ++ y.val, fun h ↦ x.property (List.append_eq_nil_iff.mp h).1⟩

private def emptyWord {s : Bool} {A : Type} (h : s = true) : Word s A := ⟨[], fun _ ↦ h⟩

private theorem word_ext {s : Bool} {A X : Type} [Mul X] (f g : Word s A → X)
    (hn : ∀ h, f (emptyWord h) = g (emptyWord h)) (hl : ∀ a, f (letter a) = g (letter a))
    (hf : ∀ x y, f (joinWord x y) = f x * f y) (hg : ∀ x y, g (joinWord x y) = g x * g y) :
    ∀ x, f x = g x := by
  rintro ⟨l, h⟩
  induction l with
  | nil => exact hn (h rfl)
  | cons a l ih =>
    cases l with
    | nil => exact hl a
    | cons b t =>
      let w : Word s A := ⟨b :: t, by simp⟩
      change f (joinWord (letter a) w) = g (joinWord (letter a) w)
      rw [hf, hg, hl, ih (by simp)]

/-- Evaluate a word by multiplying the values assigned to its letters in a finite algebra of
matching signature. Only the monoid case allows the empty word, whose value is the unit.

Sources: J.-É. Pin, “Syntactic semigroups”, §2.5. -/
def value {s b : Bool} (M : FiniteAlgebra s b) {A : Type} (v : A → M.Carrier) :
    Word s A → M.Carrier
  | ⟨[], h⟩ => M.unit (h rfl)
  | ⟨a :: l, _⟩ => FreeSemigroup.lift v ⟨a, l⟩

private theorem value_join {s b : Bool} (M : FiniteAlgebra s b) {A : Type} (v : A → M.Carrier)
    (x y : Word s A) : value M v (joinWord x y) = value M v x * value M v y := by
  rcases x with ⟨_ | ⟨a, l⟩, hx⟩
  · exact (M.unit_mul (hx rfl) _).symm
  rcases y with ⟨_ | ⟨a', l'⟩, hy⟩
  · rw [show joinWord (s := s) ⟨a :: l, hx⟩ ⟨[], hy⟩ = ⟨a :: l, hx⟩ by
      apply Subtype.ext; simp [joinWord]]
    exact (M.mul_unit (hy rfl) _).symm
  · exact map_mul (FreeSemigroup.lift v) ⟨a, l⟩ ⟨a', l'⟩

/-- Every word substitution, erasing or nonerasing according to the common word domain,
preserves concatenation.

Sources: J.-É. Pin, “Syntactic semigroups”, §2.5. -/
theorem subst_join {s : Bool} {A B : Type} (f : A → Word s B) (x y : Word s A) :
    subst f (joinWord x y) = joinWord (subst f x) (subst f y) := by
  apply Subtype.ext
  simp [subst, joinWord]

private theorem value_subst {s b : Bool} (M : FiniteAlgebra s b) {A B : Type}
    (v : B → M.Carrier) (f : A → Word s B) (x : Word s A) :
    value M v (subst f x) = value M (fun a ↦ value M v (f a)) x := by
  apply word_ext (fun w ↦ value M v (subst f w)) _ (fun _ ↦ rfl) _ _ (value_join _ _) x
  · intro a; simp only [subst_letter]; rfl
  · intro x y; rw [subst_join, value_join]

private theorem map_value {s b : Bool} {M N : FiniteAlgebra s b} {f : M.Carrier → N.Carrier}
    (hf : IsMorphism M N f) {A : Type} (v : A → M.Carrier) (x : Word s A) :
    f (value M v x) = value N (f ∘ v) x := by
  apply word_ext (fun x ↦ f (value M v x)) (value N (f ∘ v)) (fun h ↦ hf.2.1 h)
    (fun _ ↦ rfl) _ (value_join _ _) x
  intro x y
  rw [value_join, hf.1]

private theorem contexts_preserve {s : Bool} {A Q : Type} [Mul Q] [PartialOrder Q]
    (q : Word s A → Q) (hm : ∀ x y, q (joinWord x y) = q x * q y)
    (mono : ∀ {x y p r : Q}, x ≤ y → p ≤ r → x * p ≤ y * r)
    (u v : List A) (x y : Word s A) (h : q x ≤ q y) : q (context u v x) ≤ q (context u v y) := by
  have left (u : List A) (x y : Word s A) (h : q x ≤ q y) :
      q (context u [] x) ≤ q (context u [] y) := by
    cases u with
    | nil => simpa only [show ∀ z : Word s A, context [] [] z = z by
                            intro z; apply Subtype.ext; simp [context]] using h
    | cons a t =>
      let w : Word s A := ⟨a :: t, by simp⟩
      have eq (z : Word s A) : context (a :: t) [] z = joinWord w z := by
        apply Subtype.ext; simp [context, joinWord, w]
      rw [eq, eq, hm, hm]; exact mono le_rfl h
  cases v with
  | nil => exact left u x y h
  | cons a t =>
    let w : Word s A := ⟨a :: t, by simp⟩
    have eq (z : Word s A) : context u (a :: t) z = joinWord (context u [] z) w := by
      apply Subtype.ext; simp [context, joinWord, w]
    rw [eq, eq, hm, hm]; exact mono (left u x y h) le_rfl

/-- Present a finite (ordered or discrete) semigroup or monoid using its whole carrier as a
finite alphabet and multiplication as evaluation. A single-letter word represents its letter.

Sources: J.-É. Pin, “Syntactic semigroups”, §§2.3, 2.5, 4.2. -/
def presentation {s b : Bool} (M : FiniteAlgebra s b) : WordQuotient s b where
  Alphabet := M.Carrier
  Carrier := M.Carrier
  val := value M id
  onto x := ⟨letter x, rfl⟩
  stable := by exact contexts_preserve _ (value_join _ _) M.stable
  eq_of_discrete := M.eq_of_discrete

private noncomputable def reprWord {s b : Bool} (T : WordQuotient s b) (x : T.Carrier) :=
  (T.onto x).choose

private theorem val_repr {s b : Bool} (T : WordQuotient s b) (x : T.Carrier) :
    T.val (reprWord T x) = x := (T.onto x).choose_spec

private theorem join_mono {s b : Bool} (T : WordQuotient s b) {x y u v : Word s T.Alphabet}
    (h : T.val x ≤ T.val y) (k : T.val u ≤ T.val v) :
    T.val (joinWord x u) ≤ T.val (joinWord y v) := by
  have hr := T.stable [] u.val x y h
  have hl := T.stable y.val [] u v k
  have eq (a c : Word s T.Alphabet) : context a.val [] c = joinWord a c := by
    apply Subtype.ext; simp [context, joinWord]
  rw [eq, eq] at hl
  exact le_trans hr hl

/-- In a finite word quotient, multiply two elements by concatenating representatives and taking
the quotient value. Context stability makes this independent of the representatives.

Sources: J.-É. Pin, “Syntactic semigroups”, §2.3. -/
noncomputable def product {s b : Bool} (T : WordQuotient s b) (x y : T.Carrier) :=
  T.val (joinWord (T.onto x).choose (T.onto y).choose)

/-- In a finite ordered word quotient the product of two word values is the value of their
concatenation, for either word domain and either choice of order.

Sources: J.-É. Pin, “Syntactic semigroups”, §2.3. -/
theorem product_val {s b : Bool} (T : WordQuotient s b) (x y : Word s T.Alphabet) :
    product T (T.val x) (T.val y) = T.val (joinWord x y) := by
  apply le_antisymm
  · exact join_mono T (val_repr _ _).le (val_repr _ _).le
  · exact join_mono T (val_repr _ _).ge (val_repr _ _).ge

/-- Forget the alphabet of a finite ordered word quotient. Its carrier, order and finiteness
are unchanged, multiplication is induced by concatenation, and the empty word represents the
identity in the monoid case.

Sources: J.-É. Pin, “Syntactic semigroups”, §§2.2–2.3. -/
noncomputable def algebra {s b : Bool} (T : WordQuotient s b) : FiniteAlgebra s b where
  Carrier := T.Carrier
  semigroup := by
    refine { mul := product T, mul_assoc := ?_ }
    intro a c d
    obtain ⟨x, rfl⟩ := T.onto a
    obtain ⟨y, rfl⟩ := T.onto c
    obtain ⟨z, rfl⟩ := T.onto d
    change product T (product T _ _) _ = product T _ (product T _ _)
    simp only [product_val]
    apply congrArg T.val
    apply Subtype.ext
    exact List.append_assoc _ _ _
  order := T.order
  stable := by
    intro x y p q h k
    have hx : T.val (reprWord T x) ≤ T.val (reprWord T y) := by rwa [val_repr, val_repr]
    have hp : T.val (reprWord T p) ≤ T.val (reprWord T q) := by rwa [val_repr, val_repr]
    exact join_mono T hx hp
  unit h := T.val ⟨[], fun _ ↦ h⟩
  unit_mul := by
    intro h a; obtain ⟨x, rfl⟩ := T.onto a
    exact product_val T (emptyWord h) x
  mul_unit := by
    intro h a; obtain ⟨x, rfl⟩ := T.onto a
    change product T _ _ = _
    rw [product_val]; congr 1; apply Subtype.ext; simp [joinWord]
  eq_of_discrete := T.eq_of_discrete

private theorem read_subst {s b : Bool} (T : WordQuotient s b) {A : Type}
    (f : A → Word s T.Alphabet) (x : Word s A) :
    T.val (subst f x) = value (algebra T) (fun a ↦ T.val (f a)) x := by
  apply word_ext (X := (algebra T).Carrier) (fun w ↦ T.val (subst f w))
    (value (algebra T) (fun a ↦ T.val (f a))) (fun _ ↦ rfl) _ _ (value_join _ _) x
  · intro a; rw [subst_letter]; rfl
  · intro x y; rw [subst_join]; exact (product_val _ _ _).symm

private theorem read_id {s b : Bool} (T : WordQuotient s b) (x : Word s T.Alphabet) :
    T.val x = value (algebra T) (fun a ↦ T.val (letter a)) x := by
  apply word_ext (X := (algebra T).Carrier) T.val (value (algebra T) (fun a ↦ T.val (letter a)))
    (fun _ ↦ rfl) (fun _ ↦ rfl) _ (value_join _ _) x
  exact fun x y ↦ (product_val _ _ _).symm

private def joint {s b : Bool} {A : Type} [Finite A] {I : Type} [Finite I]
    (U : I → WordQuotient s b) (f : ∀ i, A → Word s (U i).Alphabet) : WordQuotient s b where
  Alphabet := A
  Carrier := Set.range (fun (x : Word s A) i ↦ (U i).val (subst (f i) x))
  val x := ⟨_, x, rfl⟩
  onto := by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩
  stable := by
    intro u v x y hxy i
    let p := u.flatMap (fun a ↦ (f i a).val)
    let q := v.flatMap (fun a ↦ (f i a).val)
    have eq (z : Word s A) : subst (f i) (context u v z) = context p q (subst (f i) z) := by
      apply Subtype.ext; simp [subst, context, p, q]
    change (U i).val (subst _ _) ≤ (U i).val (subst _ _)
    rw [eq, eq]; exact (U i).stable _ _ _ _ (hxy i)
  eq_of_discrete := by
    intro hb x y hxy
    change ∀ i, x.val i ≤ y.val i at hxy
    exact Subtype.ext (funext fun i ↦ (U i).eq_of_discrete hb (hxy i))

private noncomputable def descend {s b : Bool} (R : WordQuotient s b) {X : Type}
    (q : Word s R.Alphabet → X) (a : R.Carrier) := q (reprWord R a)

private theorem descend_val {s b : Bool} (R : WordQuotient s b) {X : Type} [PartialOrder X]
    {q : Word s R.Alphabet → X} (hm : ∀ x y, R.val x ≤ R.val y → q x ≤ q y)
    (x : Word s R.Alphabet) : descend R q (R.val x) = q x :=
  le_antisymm (hm _ _ (val_repr _ _).le) (hm _ _ (val_repr _ _).ge)

private theorem descend_isMorphism {s b : Bool} (R : WordQuotient s b) (N : FiniteAlgebra s b)
    (q : Word s R.Alphabet → N.Carrier) (hm : ∀ x y, R.val x ≤ R.val y → q x ≤ q y)
    (hmul : ∀ x y, q (joinWord x y) = q x * q y) (hn : ∀ h, q (emptyWord h) = N.unit h) :
    IsMorphism (algebra R) N (descend R q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    obtain ⟨x, rfl⟩ := R.onto a
    obtain ⟨y, rfl⟩ := R.onto b
    change descend R q (product R _ _) = _
    rw [product_val, descend_val R hm, descend_val R hm, descend_val R hm, hmul]
  · intro h
    exact (descend_val R hm (emptyWord h)).trans (hn h)
  · intro a b h
    exact hm _ _ ((val_repr R a).le.trans (h.trans (val_repr R b).ge))

private theorem algebra_closed {s b : Bool} {P : Set (FiniteAlgebra s b)} (hP : IsFiniteVariety P) :
    ProductDivisionClosed (algebra ⁻¹' P) := by
  classical
  intro T I _ U f hU hd
  let R := joint U f
  have hr : ∀ x y, R.val x ≤ R.val y → T.val x ≤ T.val y := hd
  let g (i : I) (x : Word s T.Alphabet) := (U i).val (subst (f i) x)
  have hi i : ∀ x y, R.val x ≤ R.val y → g i x ≤ g i y := fun _ _ h ↦ h i
  refine hP (algebra T) (algebra R) I (fun i ↦ algebra (U i)) hU (descend R T.val)
    (descend_isMorphism R (algebra T) _ hr (fun x y ↦ (product_val T x y).symm) (fun _ ↦ rfl))
    ?_ (fun i ↦ descend R (g i)) ?_ ?_
  · intro t; obtain ⟨x, rfl⟩ := T.onto t; exact ⟨R.val x, descend_val R hr x⟩
  · intro i
    apply descend_isMorphism _ _ _ (hi i) _ (fun _ ↦ rfl)
    intro x y
    exact (congrArg (U i).val (subst_join (f i) x y)).trans
      (product_val (U i) (subst (f i) x) (subst (f i) y)).symm
  · intro x y hh i
    obtain ⟨u, rfl⟩ := R.onto x
    obtain ⟨v, rfl⟩ := R.onto y
    exact (descend_val R (hi i) u).ge.trans ((hh i).trans (descend_val R (hi i) v).le)

private theorem presentation_closed {s b : Bool} {P : Set (WordQuotient s b)}
    (hP : ProductDivisionClosed P) : IsFiniteVariety (presentation ⁻¹' P) := by
  classical
  intro T B I _ U hU e he onto f hf reflect
  let lift (a : T.Carrier) := (onto a).choose
  let g (i : I) (a : T.Carrier) : Word s (U i).Carrier := letter (f i (lift a))
  apply hP (presentation T) I (fun i ↦ presentation (U i)) g hU
  intro x y hxy
  have hc i (w : Word s T.Carrier) : (presentation (U i)).val (subst (g i) w) =
      f i (value B lift w) := (value_subst (U i) id (g i) w).trans ((map_value (hf i) lift w).symm)
  have hs : value B lift x ≤ value B lift y := reflect _ _ (fun i ↦ by
    rw [← hc i x, ← hc i y]; exact hxy i)
  have t (w : Word s T.Carrier) : e (value B lift w) = (presentation T).val w := by
    rw [map_value he]
    have eq : e ∘ lift = id := funext fun a ↦ (onto a).choose_spec
    rw [eq]; rfl
  rw [← t x, ← t y]; exact he.2.2 hs

private theorem closed_map {s b : Bool} {P : Set (FiniteAlgebra s b)} (hP : IsFiniteVariety P)
    {M N : FiniteAlgebra s b} (hM : M ∈ P) (f : M.Carrier → N.Carrier) (hf : IsMorphism M N f)
    (onto : Function.Surjective f) : N ∈ P :=
  hP N M PUnit (fun _ ↦ M) (fun _ ↦ hM) f hf onto (fun _ ↦ id)
    (fun _ ↦ ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, monotone_id⟩) (fun _ _ h ↦ h PUnit.unit)

/-- In the full-carrier presentation of any finite algebra, the product induced by
concatenation is its original product, for every pair of carrier elements.

Sources: J.-É. Pin, “Syntactic semigroups”, §§2.3, 2.5. -/
theorem represent_mul {s b : Bool} (M : FiniteAlgebra s b) (x y : M.Carrier) :
    product (presentation M) x y = x * y := by
  exact (product_val (presentation M) (letter x) (letter y)).trans
    (value_join M id (letter x) (letter y))

private theorem recover_algebra {s b : Bool} {P : Set (FiniteAlgebra s b)} (hP : IsFiniteVariety P)
    (M : FiniteAlgebra s b) : algebra (presentation M) ∈ P ↔ M ∈ P := by
  constructor
  · intro h
    exact closed_map hP h id ⟨represent_mul M, fun _ ↦ rfl, monotone_id⟩ Function.surjective_id
  · intro h
    exact closed_map hP h id ⟨fun x y ↦ (represent_mul M x y).symm, fun _ ↦ rfl, monotone_id⟩
      Function.surjective_id

private theorem recover_presentation {s b : Bool} {P : Set (WordQuotient s b)}
    (hP : ProductDivisionClosed P) (T : WordQuotient s b) :
    presentation (algebra T) ∈ P ↔ T ∈ P := by
  constructor
  · intro h
    let f (a : T.Alphabet) : Word s T.Carrier := letter (T.val (letter a))
    apply hP T PUnit (fun _ ↦ presentation (algebra T)) (fun _ ↦ f) (fun _ ↦ h)
    intro x y k
    have eq (w : Word s T.Alphabet) : (presentation (algebra T)).val (subst f w) = T.val w :=
      (value_subst (algebra T) id f w).trans (read_id T w).symm
    rw [← eq x, ← eq y]; exact k PUnit.unit
  · intro h
    apply hP (presentation (algebra T)) PUnit (fun _ ↦ T) (fun _ ↦ reprWord T) (fun _ ↦ h)
    intro x y k
    have eq (w : Word s T.Carrier) : T.val (subst (reprWord T) w) =
        (presentation (algebra T)).val w := by
      rw [read_subst]
      simp only [val_repr]
      rfl
    rw [← eq x, ← eq y]; exact k PUnit.unit

/-- Classes of finite algebras closed under division of finite products are equivalent to
product-division-closed classes of their finite word presentations. Each algebra is presented
by its full carrier; conversely, each quotient has multiplication induced by concatenation.

Sources: J.-É. Pin, “Syntactic semigroups”, §§2.3, 2.5, 4.2; derived here. -/
noncomputable def presentationEquiv (s b : Bool) :
    {P : Set (FiniteAlgebra s b) // IsFiniteVariety P} ≃
      {P : Set (WordQuotient s b) // ProductDivisionClosed P} where
  toFun P := ⟨algebra ⁻¹' P.1, by exact algebra_closed P.2⟩
  invFun P := ⟨presentation ⁻¹' P.1, by exact presentation_closed P.2⟩
  left_inv P := Subtype.ext (Set.ext (by exact recover_algebra P.2))
  right_inv P := Subtype.ext (Set.ext (by exact recover_presentation P.2))

/-- Finite semigroup pseudovarieties correspond bijectively to Boolean varieties of recognizable
languages of nonempty words over finite alphabets. The maps take recognized languages and the
variety generated by their syntactic semigroups, respectively.

Sources: J.-É. Pin, “Syntactic semigroups”, §4.2, Corollary 4.8. -/
noncomputable def semigroupVarietyEquiv :=
  (presentationEquiv false true).trans (quotientVarietyEquiv false true)

/-- Finite ordered monoid pseudovarieties correspond bijectively to positive varieties of
recognizable languages of all words over finite alphabets. The maps take recognized languages
and the variety generated by their ordered syntactic monoids, respectively.

Sources: J.-É. Pin, “Syntactic semigroups”, §4.2, Theorem 4.9. -/
noncomputable def positiveMonoidVarietyEquiv :=
  (presentationEquiv true false).trans (quotientVarietyEquiv true false)

/-- Finite ordered semigroup pseudovarieties correspond bijectively to positive varieties of
recognizable languages of nonempty words over finite alphabets. The maps take recognized
languages and the variety generated by their ordered syntactic semigroups, respectively.

Sources: J.-É. Pin, “Syntactic semigroups”, §4.2, Theorem 4.7. -/
noncomputable def positiveSemigroupVarietyEquiv :=
  (presentationEquiv false false).trans (quotientVarietyEquiv false false)

/-- In either word domain, each positive or Boolean variety of recognizable languages over
finite alphabets is the family recognized by a unique pseudovariety of finite algebras, ordered
in the positive case and discrete in the Boolean case. Its inverse class is generated by the
syntactic quotients, as in `quotientVarietyEquiv`.

Sources: J.-É. Pin, “Syntactic semigroups”, §4.2, Theorems 4.7, 4.9 and Corollaries 4.8, 4.10. -/
theorem eilenberg_variety_theorem (s b : Bool) (V : ∀ (A : Type) [Finite A], Set (Set (Word s A)))
    (hV : LanguageVariety b V) : ∃! P : {P : Set (FiniteAlgebra s b) // IsFiniteVariety P},
      ∀ (A : Type) [Finite A] (L : Set (Word s A)),
        L ∈ V A ↔ L ∈ languages (algebra ⁻¹' P.1) A := by
  let e := (presentationEquiv s b).trans (quotientVarietyEquiv s b)
  let v : {V : ∀ (A : Type) [Finite A], Set (Set (Word s A)) // LanguageVariety b V} := ⟨V, hV⟩
  refine ⟨e.symm v, ?_, ?_⟩
  · intro A _ L
    change L ∈ v.1 A ↔ L ∈ (e (e.symm v)).1 A
    rw [Equiv.apply_symm_apply]
  · intro P hp
    apply e.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    funext A _
    exact Set.ext fun L ↦ (hp A L).symm

/-- For a finite alphabet and a language whose usual syntactic monoid is finite, its restriction
to either word domain is recognized by a given pseudovariety exactly when the syntactic algebra
of that restriction belongs to the pseudovariety, with Pin's order in the positive case.

Sources: J.-É. Pin, “Syntactic semigroups”, §§3.2, 4.2. -/
theorem mem_iff_syntacticAlgebra (s b : Bool) (P : Set (FiniteAlgebra s b)) (hP : IsFiniteVariety P)
    {A : Type} [Finite A] (L : Language A) [Finite (SyntacticMonoid L)] :
    {w : Word s A | w.val ∈ L} ∈ languages (algebra ⁻¹' P) A ↔
      algebra (syntacticPresentation s b L) ∈ P :=
  mem_languages_iff_syntactic (by exact algebra_closed hP) _ _
    (isSyntactic_syntacticPresentation s b L)

/-- Over a finite alphabet, the language family of any finite-algebra pseudovariety is
unchanged if its morphisms need not be onto their targets. This is equality of families,
not equivalence of the two conventions for a fixed member. It holds for ordinary and ordered
algebras, on both all words and nonempty words.

Sources: J.-É. Pin, “Syntactic semigroups”, §§2.3, 3.1, 4.2; derived by image restriction. -/
theorem languages_eq_arbitraryMorphismFamily {s b : Bool} {P : Set (FiniteAlgebra s b)}
    (hP : IsFiniteVariety P) (A : Type) [Finite A] : languages (algebra ⁻¹' P) A =
      {L | ∃ T : WordQuotient s b, algebra T ∈ P ∧ RecognizedByMorphism T L} :=
  Set.ext fun L ↦ mem_languages_iff_recognizedByMorphism (by exact algebra_closed hP) L

end Cslib.Language.Varieties
