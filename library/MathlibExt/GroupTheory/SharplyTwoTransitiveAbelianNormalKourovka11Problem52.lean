/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Basic.Countable.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.Group

/-!
# A sharply 2-transitive group whose abelian normal subgroups are trivial

Problem 11.52 of the Kourovka Notebook is about commutative normal subgroups of sharply
2-transitive groups. `sharplyTwoTransitiveHasAbelianNormal_refuted` shows that there need not be
any besides the trivial one.

The private declarations construct such a group as the union of a chain of countable groups.

* `Gluing G X` is a partial bijection between two subsets of a `G`-set `X` that is equivariant for
  two isomorphic subgroups of `G`, and `Gluing.glued` is the permutation group on normal words that
  `G` and a permutation extending this partial bijection generate.
* `IsSharp G X` says that a nontrivial element of `G` fixes at most one point of `X`, and none if
  it is an involution. `exists_extension` enlarges a sharp action so that a new group element maps
  one given pair of points to another.
* `Stage` is a countable group with a subgroup and an involution satisfying `IsGood`, the
  conditions under which the action on the cosets of the subgroup is sharp.
-/

namespace MathlibExt.GroupTheory.SharplyTwoTransitiveAbelianNormalKourovka11Problem52Wanted

variable {G X : Type*} [Group G] [MulAction G X]

/-! ### Words over a group with an added letter -/

/-- The word `g₁ f^±1 g₂ f^±1 ⋯ gₙ f^±1 x` in elements of `G` and an added letter `f`, ending in a
point of `X`. In `cons g e y` the letter is `f` if `e = true` and `f⁻¹` if `e = false`. -/
private inductive Word (G X : Type*)
  | base (x : X) : Word G X
  | cons (g : G) (e : Bool) (y : Word G X) : Word G X

namespace Word

private instance instMulAction : MulAction G (Word G X) where
  smul g y := match y with
    | base x => base (g • x)
    | cons h e y => cons (g * h) e y
  one_smul y := match y with
    | base x => congrArg base (one_smul G x)
    | cons h e y => congrArg (cons · e y) (one_mul h)
  mul_smul g g' y := match y with
    | base x => congrArg base (mul_smul g g' x)
    | cons h e y => congrArg (cons · e y) (mul_assoc g g' h)

private theorem smul_base (g : G) (x : X) : g • (base x : Word G X) = base (g • x) := rfl

private theorem smul_cons (g h : G) (e : Bool) (y : Word G X) :
    g • cons h e y = cons (g * h) e y := rfl

/-- The number of added letters of a word. -/
private def length : Word G X → ℕ
  | base _ => 0
  | cons _ _ y => length y + 1

private theorem length_smul (g : G) (y : Word G X) : length (g • y) = length y := by
  cases y <;> rfl

end Word

open Word

/-- If a subgroup `S` acts freely on `X`, there is an equivariant map from `X` to `S`. -/
private theorem exists_equivariant (S : Subgroup G) (h : ∀ s ∈ S, ∀ x : X, s • x = x → s = 1) :
    ∃ k : X → G, (∀ x, k x ∈ S) ∧ ∀ s ∈ S, ∀ x, k (s • x) = s * k x := by
  let r : X → X := fun x ↦ (Quotient.mk (MulAction.orbitRel S X) x).out
  have hr : ∀ x, ∃ s : S, s • r x = x := fun x ↦
    (MulAction.orbitRel S X).symm (Quotient.exact (Quotient.out_eq _))
  choose k hk using hr
  refine ⟨fun x ↦ k x, fun x ↦ (k x).2, fun s hs x ↦ ?_⟩
  have hrs : r (s • x) = r x := congrArg Quotient.out
    (Quotient.sound ⟨⟨s, hs⟩, rfl⟩ : Quotient.mk (MulAction.orbitRel S X) (s • x) = _)
  have h1 : (k (s • x) : G) • r x = s • x := hrs ▸ hk (s • x)
  have h2 : (k x : G) • r x = x := hk x
  refine (inv_mul_eq_one.mp
    (h _ (mul_mem (inv_mem (mul_mem hs (k x).2)) (k (s • x)).2) (r x) ?_)).symm
  rw [mul_smul, h1, mul_inv_rev, mul_smul, inv_smul_smul, inv_smul_eq_iff, h2]

/-! ### Extending a partial bijection to a permutation of normal words -/

/-- An equivariant partial bijection of a `G`-set `X`. The bijection is `F true`, from `D true` to
`D false`, with inverse `F false`. It is equivariant for the isomorphism `φ true` from `S true` to
`S false`, whose inverse is `φ false`. The equivariant map `k e` marks one word in each orbit of
`S e` on words, the one where it takes the value `1`; its existence makes `S e` act freely on `X`.
-/
private structure Gluing (G X : Type*) [Group G] [MulAction G X] where
  S : Bool → Subgroup G
  D : Bool → Set X
  φ : Bool → G → G
  F : Bool → X → X
  k : Bool → Word G X → G
  φ_mem : ∀ e, ∀ s ∈ S e, φ e s ∈ S !e
  φ_mul : ∀ e, ∀ s ∈ S e, ∀ s' ∈ S e, φ e (s * s') = φ e s * φ e s'
  φ_inv : ∀ e, ∀ s ∈ S e, φ (!e) (φ e s) = s
  D_smul : ∀ e, ∀ s ∈ S e, ∀ x ∈ D e, s • x ∈ D e
  F_mem : ∀ e, ∀ x ∈ D e, F e x ∈ D !e
  F_inv : ∀ e, ∀ x ∈ D e, F (!e) (F e x) = x
  F_smul : ∀ e, ∀ s ∈ S e, ∀ x ∈ D e, F e (s • x) = φ e s • F e x
  k_mem : ∀ e y, k e y ∈ S e
  k_smul : ∀ e, ∀ s ∈ S e, ∀ y, k e (s • y) = s * k e y

namespace Gluing

variable (M : Gluing G X)

/-- The words `s f^±1 ⋯` with the letter given by `e` and `s` in the subgroup that this letter can
be moved across. -/
private def Starts (e : Bool) : Word G X → Prop
  | base _ => False
  | cons g e' _ => e' = e ∧ g ∈ M.S !e

/-- The points of `X` where the partial bijection given by `e` is defined, as words. -/
private def InDom (e : Bool) : Word G X → Prop
  | base x => x ∈ M.D e
  | cons _ _ _ => False

/-- Normal words: no letter cancels against the next one or acts through the partial bijection,
and the rest of the word after each letter is a marked representative. -/
private def IsNormal : Word G X → Prop
  | base _ => True
  | cons _ e y => IsNormal y ∧ M.k e y = 1 ∧ ¬ M.Starts (!e) y ∧ ¬ M.InDom e y

/-- Put the letter given by `e` in front of a word, and normalize. -/
private def push (e : Bool) (y : Word G X) : Word G X :=
  cons (M.φ e (M.k e y)) e ((M.k e y)⁻¹ • y)

open Classical in
/-- The action of the letter given by `e` on normal words. -/
private noncomputable def letter (e : Bool) : Word G X → Word G X
  | base x => if x ∈ M.D e then base (M.F e x) else M.push e (base x)
  | cons g e' y => if e' = (!e) ∧ g ∈ M.S e then M.φ e g • y else M.push e (cons g e' y)

variable {M} {e : Bool} {s g : G} {y : Word G X}

private theorem starts_smul (hs : s ∈ M.S !e) : M.Starts e (s • y) ↔ M.Starts e y := by
  cases y
  · exact Iff.rfl
  · simp only [smul_cons, Starts, (M.S !e).mul_mem_cancel_left hs]

private theorem inDom_smul (hs : s ∈ M.S e) : M.InDom e (s • y) ↔ M.InDom e y := by
  cases y with
  | base x => exact ⟨fun h ↦ inv_smul_smul s x ▸ M.D_smul e _ (inv_mem hs) _ h, M.D_smul e s hs x⟩
  | cons => exact Iff.rfl

private theorem isNormal_smul (g : G) (h : M.IsNormal y) : M.IsNormal (g • y) := by
  cases y
  · trivial
  · exact h

private theorem Starts.eq_and_mem {e' : Bool} (h : M.Starts e y) (h' : M.Starts e' (g • y)) :
    e = e' ∧ g ∈ M.S !e := by
  cases y with
  | base => exact h.elim
  | cons =>
    obtain ⟨rfl, h1⟩ := h
    obtain ⟨rfl, h2⟩ := h'
    exact ⟨rfl, ((M.S _).mul_mem_cancel_right h1).mp h2⟩

private theorem Starts.not_inDom_smul {e' : Bool} (h : M.Starts e y) : ¬ M.InDom e' (g • y) := by
  cases y with
  | base => exact h.elim
  | cons => exact id

private theorem Starts.exists_eq (h : M.Starts (!e) y) : ∃ g ∈ M.S e, ∃ z, y = cons g (!e) z := by
  cases y with
  | base => exact h.elim
  | cons g e' z =>
    obtain ⟨rfl, h1⟩ := h
    exact ⟨g, by rwa [Bool.not_not] at h1, z, rfl⟩

private theorem InDom.exists_eq (h : M.InDom e y) : ∃ x ∈ M.D e, y = base x := by
  cases y with
  | base x => exact ⟨x, h, rfl⟩
  | cons => exact h.elim

private theorem letter_of_mem {x : X} (h : x ∈ M.D e) : M.letter e (base x) = base (M.F e x) :=
  ite_eq_left h

private theorem letter_cons (h : g ∈ M.S e) : M.letter e (cons g (!e) y) = M.φ e g • y :=
  ite_eq_left ⟨rfl, h⟩

private theorem letter_eq_push (h1 : ¬ M.Starts (!e) y) (h2 : ¬ M.InDom e y) :
    M.letter e y = M.push e y := by
  cases y with
  | base x => exact ite_eq_right h2
  | cons g e' y => exact ite_eq_right fun h ↦ h1 ⟨h.1, by rw [Bool.not_not]; exact h.2⟩

private theorem starts_push : M.Starts e (M.push e y) := ⟨rfl, M.φ_mem _ _ (M.k_mem _ _)⟩

private theorem length_push : (M.push e y).length = y.length + 1 := by
  rw [push, Word.length, length_smul]

private theorem isNormal_letter (e : Bool) (h : M.IsNormal y) : M.IsNormal (M.letter e y) := by
  by_cases h1 : M.Starts (!e) y
  · obtain ⟨g, hg, z, rfl⟩ := h1.exists_eq
    rw [letter_cons hg]
    exact isNormal_smul _ h.1
  by_cases h2 : M.InDom e y
  · obtain ⟨x, hx, rfl⟩ := h2.exists_eq
    rw [letter_of_mem hx]
    trivial
  rw [letter_eq_push h1 h2]
  have hk := inv_mem (M.k_mem e y)
  exact ⟨isNormal_smul _ h, by rw [M.k_smul e _ hk, inv_mul_cancel],
    by rwa [starts_smul (by rwa [Bool.not_not])], by rwa [inDom_smul hk]⟩

private theorem letter_not_letter (e : Bool) (h : M.IsNormal y) :
    M.letter (!e) (M.letter e y) = y := by
  by_cases h1 : M.Starts (!e) y
  · obtain ⟨g, hg, z, rfl⟩ := h1.exists_eq
    obtain ⟨-, hk, hW, hD⟩ := h
    have hφ := M.φ_mem e g hg
    rw [letter_cons hg, letter_eq_push (by rwa [starts_smul (by rwa [Bool.not_not])])
      (by rwa [inDom_smul hφ]), push, M.k_smul _ _ hφ, hk, mul_one, M.φ_inv e g hg, inv_smul_smul]
  by_cases h2 : M.InDom e y
  · obtain ⟨x, hx, rfl⟩ := h2.exists_eq
    rw [letter_of_mem hx, letter_of_mem (M.F_mem e x hx), M.F_inv e x hx]
  have hk := M.k_mem e y
  have h3 := letter_cons (y := (M.k e y)⁻¹ • y) (M.φ_mem _ _ hk)
  rw [Bool.not_not] at h3
  rw [letter_eq_push h1 h2, push, h3, M.φ_inv e _ hk, smul_inv_smul]

private theorem letter_smul (hs : s ∈ M.S e) (y : Word G X) :
    M.letter e (s • y) = M.φ e s • M.letter e y := by
  by_cases h1 : M.Starts (!e) y
  · obtain ⟨g, hg, z, rfl⟩ := h1.exists_eq
    rw [letter_cons hg, smul_cons, letter_cons (mul_mem hs hg), M.φ_mul e s hs g hg, mul_smul]
  by_cases h2 : M.InDom e y
  · obtain ⟨x, hx, rfl⟩ := h2.exists_eq
    rw [letter_of_mem hx, smul_base, letter_of_mem (M.D_smul e s hs x hx), M.F_smul e s hs x hx,
      smul_base]
  have hk := M.k_mem e y
  rw [letter_eq_push h1 h2, letter_eq_push (by rwa [starts_smul (by rwa [Bool.not_not])])
    (by rwa [inDom_smul hs]), push, push, M.k_smul e s hs, M.φ_mul e s hs _ hk, smul_cons,
    mul_inv_rev, mul_smul, inv_smul_smul]

variable (M) in
/-- The set of normal words. -/
private abbrev NormalWord : Type _ := {y : Word G X // M.IsNormal y}

private instance instMulActionNormalWord : MulAction G M.NormalWord where
  smul g y := ⟨g • y.1, isNormal_smul g y.2⟩
  one_smul y := Subtype.ext (one_smul G y.1)
  mul_smul g h y := Subtype.ext (mul_smul g h y.1)

variable (M) in
/-- The base group as permutations of the normal words. -/
private def rho : G →* Equiv.Perm M.NormalWord := MulAction.toPermHom G M.NormalWord

variable (M) in
/-- The letter given by `e` as a permutation of the normal words. -/
private noncomputable def letterPerm (e : Bool) : Equiv.Perm M.NormalWord where
  toFun y := ⟨M.letter e y.1, isNormal_letter e y.2⟩
  invFun y := ⟨M.letter (!e) y.1, isNormal_letter (!e) y.2⟩
  left_inv y := Subtype.ext (letter_not_letter e y.2)
  right_inv y := Subtype.ext (by simpa using letter_not_letter (!e) y.2)

private theorem letterPerm_not (e : Bool) : M.letterPerm (!e) = (M.letterPerm e)⁻¹ :=
  Equiv.ext fun _ ↦ Subtype.ext rfl

private theorem letterPerm_mul_rho (hs : s ∈ M.S e) :
    M.letterPerm e * M.rho s = M.rho (M.φ e s) * M.letterPerm e :=
  Equiv.ext fun y ↦ Subtype.ext (letter_smul hs y.1)

/-! ### Shortest words in a conjugacy class -/

variable (M) in
/-- The permutation `f^±1 g₁ f^±1 g₂ ⋯ f^±1 gₙ` of the normal words. -/
private noncomputable def eval (l : List (Bool × G)) : Equiv.Perm M.NormalWord :=
  (l.map fun a ↦ M.letterPerm a.1 * M.rho a.2).prod

private theorem eval_nil : M.eval [] = 1 := rfl

private theorem eval_cons (a : Bool × G) (l : List (Bool × G)) :
    M.eval (a :: l) = M.letterPerm a.1 * M.rho a.2 * M.eval l := by simp [eval]

private theorem eval_append (l l' : List (Bool × G)) :
    M.eval (l ++ l') = M.eval l * M.eval l' := by simp [eval]

private theorem eval_concat (l : List (Bool × G)) (a : Bool × G) :
    M.eval (l ++ [a]) = M.eval l * (M.letterPerm a.1 * M.rho a.2) := by
  rw [eval_append, eval_cons, eval_nil, mul_one]

private theorem eval_cons_apply (a : Bool × G) (l : List (Bool × G)) (p : M.NormalWord) :
    (M.eval (a :: l) p).1 = M.letter a.1 (a.2 • (M.eval l p).1) := by
  rw [eval_cons]; rfl

variable (M) in
/-- The permutation given by `l` is not conjugate to an element of the base group, nor to a
permutation given by a shorter list. -/
private structure Shortest (l : List (Bool × G)) : Prop where
  not_isConj_rho : ∀ g, ¬ IsConj (M.rho g) (M.eval l)
  length_le : ∀ l', IsConj (M.eval l') (M.eval l) → l.length ≤ l'.length

variable {l l' : List (Bool × G)} {a b : Bool × G} {p q : M.NormalWord}

private theorem isConj_concat (g : G) (l : List (Bool × G)) (a : Bool × G) :
    IsConj (M.eval (l ++ [(a.1, a.2 * g)])) (M.rho g * M.eval (l ++ [a])) := by
  rw [eval_concat, eval_concat, map_mul]
  exact isConj_iff.mpr ⟨M.rho g, by group⟩

private theorem Shortest.ne_nil (h : M.Shortest l) : l ≠ [] := by
  rintro rfl
  exact h.not_isConj_rho 1 (by rw [map_one, eval_nil])

private theorem Shortest.rotate (h : M.Shortest (l ++ l')) : M.Shortest (l' ++ l) := by
  have hc : IsConj (M.eval (l' ++ l)) (M.eval (l ++ l')) := by
    rw [eval_append, eval_append]
    exact isConj_iff.mpr ⟨M.eval l, by group⟩
  refine ⟨fun g hg ↦ h.not_isConj_rho g (hg.trans hc), fun m hm ↦ ?_⟩
  simpa [add_comm] using h.length_le m (hm.trans hc)

/-- In a shortest word, no two consecutive letters cancel. -/
private theorem Shortest.notMem (h : M.Shortest (a :: b :: l)) (hab : b.1 = !a.1) :
    a.2 ∉ M.S a.1 := by
  intro ha
  have h1 : M.eval (a :: b :: l) = M.rho (M.φ a.1 a.2 * b.2) * M.eval l := by
    rw [eval_cons, eval_cons, letterPerm_mul_rho ha, hab, letterPerm_not, map_mul]
    group
  rcases List.eq_nil_or_concat' l with rfl | ⟨m, c, rfl⟩
  · exact h.not_isConj_rho _ (by rw [h1, eval_nil, mul_one])
  · have h2 := h.length_le _ (h1 ▸ isConj_concat _ m c)
    simp only [List.length_append, List.length_cons, List.length_nil] at h2
    omega

private theorem Shortest.isChain (h : M.Shortest l) :
    l.IsChain fun a b ↦ b.1 = (!a.1) → a.2 ∉ M.S a.1 := by
  rw [List.isChain_iff_forall_rel_of_append_cons_cons]
  rintro a b l₁ l₂ rfl
  exact (h.rotate : M.Shortest ((a :: b :: l₂) ++ l₁)).notMem

/-- If the last letter of a reduced word lengthens a normal word, then all its letters do. -/
private theorem length_eval (hl : l.IsChain fun a b ↦ b.1 = (!a.1) → a.2 ∉ M.S a.1)
    (hp : ∀ a ∈ l.getLast?, ¬ M.Starts (!a.1) (a.2 • p.1) ∧ ¬ M.InDom a.1 (a.2 • p.1)) :
    (M.eval l p).1.length = p.1.length + l.length ∧
      ∀ a ∈ l.head?, M.Starts a.1 (M.eval l p).1 := by
  induction l with
  | nil => simp [eval_nil]
  | cons a l ih =>
    obtain ⟨h1, h2, h3⟩ : ¬ M.Starts (!a.1) (a.2 • (M.eval l p).1) ∧
        ¬ M.InDom a.1 (a.2 • (M.eval l p).1) ∧
        (M.eval l p).1.length = p.1.length + l.length := by
      cases l with
      | nil => simpa [eval_nil] using hp a (by simp)
      | cons b l =>
        obtain ⟨h1, h2⟩ := ih (List.isChain_cons_cons.mp hl).2 (by simpa using hp)
        have hb := h2 b (by simp)
        refine ⟨fun hW ↦ ?_, hb.not_inDom_smul, h1⟩
        obtain ⟨h3, h4⟩ := hb.eq_and_mem hW
        exact (List.isChain_cons_cons.mp hl).1 h3 (by rwa [h3, Bool.not_not] at h4)
    rw [eval_cons_apply, letter_eq_push h1 h2]
    refine ⟨by rw [length_push, length_smul, h3, List.length_cons, add_assoc], fun b hb ↦ ?_⟩
    obtain rfl : a = b := by simpa using hb
    exact starts_push

/-- No letter of a shortest word lengthens a word that the whole word fixes. -/
private theorem Shortest.starts_or_inDom (h : M.Shortest l) (hp : M.eval l p = p)
    {l₁ l₂ : List (Bool × G)} (hl : l = l₁ ++ a :: l₂) :
    M.Starts (!a.1) (a.2 • (M.eval l₂ p).1) ∨ M.InDom a.1 (a.2 • (M.eval l₂ p).1) := by
  subst hl
  have h1 : M.Shortest ((l₂ ++ l₁) ++ [a]) := by
    have : M.Shortest ((l₁ ++ [a]) ++ l₂) := by simpa using h
    simpa using this.rotate
  have h2 : M.eval ((l₂ ++ l₁) ++ [a]) (M.eval l₂ p) = M.eval l₂ p := by
    have h3 : M.eval ((l₂ ++ l₁) ++ [a]) * M.eval l₂ = M.eval l₂ * M.eval (l₁ ++ a :: l₂) := by
      simp only [eval_append, eval_cons, eval_nil]
      group
    simpa [hp] using DFunLike.congr_fun h3 p
  by_contra hcon
  have h3 := (length_eval h1.isChain (p := M.eval l₂ p) (by simpa using hcon)).1
  rw [h2, List.length_append, List.length_singleton] at h3
  omega

private theorem length_eval_le (l : List (Bool × G)) (p : M.NormalWord)
    (h : ∀ l₁ a l₂, l = l₁ ++ a :: l₂ →
      M.Starts (!a.1) (a.2 • (M.eval l₂ p).1) ∨ M.InDom a.1 (a.2 • (M.eval l₂ p).1)) :
    (M.eval l p).1.length ≤ p.1.length ∧ ((M.eval l p).1.length = p.1.length →
      ∀ l₁ a l₂, l = l₁ ++ a :: l₂ → M.InDom a.1 (a.2 • (M.eval l₂ p).1)) := by
  induction l with
  | nil => simp [eval_nil]
  | cons b l ih =>
    obtain ⟨h1, h2⟩ := ih fun l₁ a l₂ hl ↦ h (b :: l₁) a l₂ (by simp [hl])
    rw [eval_cons_apply]
    have h3 := length_smul b.2 (M.eval l p).1
    rcases h [] b l rfl with h4 | h4
    · obtain ⟨g, hg, z, hz⟩ := h4.exists_eq
      rw [hz, letter_cons hg, length_smul]
      rw [hz, Word.length] at h3
      omega
    · obtain ⟨x, hx, hx'⟩ := h4.exists_eq
      rw [hx', letter_of_mem hx]
      rw [hx'] at h3
      change 0 = _ at h3
      change 0 ≤ _ ∧ (0 = _ → _)
      refine ⟨by omega, fun h5 l₁ a l₂ hl ↦ ?_⟩
      cases l₁ with
      | nil =>
        obtain ⟨rfl, rfl⟩ : b = a ∧ l = l₂ := by simpa using hl
        exact h4
      | cons c l₁ =>
        obtain ⟨rfl, hl'⟩ : b = c ∧ l = l₁ ++ a :: l₂ := by simpa using hl
        exact h2 (by omega) l₁ a l₂ hl'

/-- Under a shortest word, a fixed word stays in the domains of the partial bijection. -/
private theorem Shortest.exists_mem (h : M.Shortest l) (hp : M.eval l p = p)
    {l₁ l₂ : List (Bool × G)} (hl : l = l₁ ++ a :: l₂) :
    ∃ x ∈ M.D a.1, a.2 • (M.eval l₂ p).1 = base x :=
  ((length_eval_le l p fun _ _ _ hl ↦ h.starts_or_inDom hp hl).2 (by rw [hp]) l₁ a l₂ hl).exists_eq

variable (M) in
/-- Two points of a domain of the partial bijection never travel together: no element of `G` maps
two points of one domain into the other one, and only the elements of `S false` map two points of
`D false` into `D false`. -/
private structure Separated : Prop where
  notMem : ∀ e, ∀ g : G, ∀ x ∈ M.D e, ∀ y ∈ M.D e, x ≠ y → g • x ∈ M.D !e → g • y ∉ M.D !e
  mem : ∀ g : G, ∀ x ∈ M.D false, ∀ y ∈ M.D false, x ≠ y → g • x ∈ M.D false →
    g • y ∈ M.D false → g ∈ M.S false

private theorem F_ne {x y : X} (hx : x ∈ M.D e) (hy : y ∈ M.D e) (hxy : x ≠ y) :
    M.F e x ≠ M.F e y := fun h ↦ hxy (by rw [← M.F_inv e x hx, h, M.F_inv e y hy])

/-- If a shortest word fixes two points, then its last two letters are `f f⁻¹`. -/
private theorem Shortest.last_two (hM : M.Separated) (h : M.Shortest (l ++ [a, b])) (hpq : p ≠ q)
    (hp : M.eval (l ++ [a, b]) p = p) (hq : M.eval (l ++ [a, b]) q = q) :
    a.1 = true ∧ b.1 = false := by
  have e1 : l ++ [a, b] = (l ++ [a]) ++ b :: [] := by simp
  obtain ⟨x, hx, hx'⟩ := h.exists_mem hp e1
  obtain ⟨y, hy, hy'⟩ := h.exists_mem hq e1
  obtain ⟨x₁, hx₁, hx₁'⟩ := h.exists_mem hp (l₁ := l) (l₂ := [b]) rfl
  obtain ⟨y₁, hy₁, hy₁'⟩ := h.exists_mem hq (l₁ := l) (l₂ := [b]) rfl
  have hxy : x ≠ y := fun h0 ↦ hpq (Subtype.ext
    (smul_left_cancel b.2 (hx'.trans (h0 ▸ hy'.symm))))
  rw [eval_cons_apply, hx', letter_of_mem hx] at hx₁'
  rw [eval_cons_apply, hy', letter_of_mem hy] at hy₁'
  obtain rfl : a.2 • M.F b.1 x = x₁ := (base.injEq _ _).mp hx₁'
  obtain rfl : a.2 • M.F b.1 y = y₁ := (base.injEq _ _).mp hy₁'
  have hF := F_ne hx hy hxy
  have hx₂ := M.F_mem _ x hx
  have hy₂ := M.F_mem _ y hy
  have hab : b.1 = !a.1 := by
    by_contra h0
    have h1 : a.1 = !(!b.1) := by revert h0; cases a.1 <;> cases b.1 <;> simp
    rw [h1] at hx₁ hy₁
    exact hM.notMem _ a.2 _ hx₂ _ hy₂ hF hx₁ hy₁
  have hred := (h.rotate : M.Shortest ([a, b] ++ l)).notMem hab
  cases ha : a.1 with
  | true => exact ⟨rfl, by rw [hab, ha]; rfl⟩
  | false =>
    rw [ha] at hab hred hx₁ hy₁
    rw [hab] at hx₂ hy₂ hF hx₁ hy₁
    exact (hred (hM.mem a.2 _ hx₂ _ hy₂ hF hx₁ hy₁)).elim

/-- A shortest word fixes at most one point. -/
private theorem Shortest.eq_of_fixed (hM : M.Separated) (h : M.Shortest l) (hp : M.eval l p = p)
    (hq : M.eval l q = q) : p = q := by
  by_contra hpq
  rcases List.eq_nil_or_concat' l with rfl | ⟨m, a, rfl⟩
  · exact h.ne_nil rfl
  rcases List.eq_nil_or_concat' m with rfl | ⟨m, b, rfl⟩
  · -- a single letter would map two points of one domain into the other one
    obtain ⟨x, hx, hx'⟩ := h.exists_mem hp (l₁ := []) (l₂ := []) rfl
    obtain ⟨y, hy, hy'⟩ := h.exists_mem hq (l₁ := []) (l₂ := []) rfl
    have hxy : x ≠ y := fun h0 ↦ hpq (Subtype.ext
      (smul_left_cancel a.2 (hx'.trans (h0 ▸ hy'.symm))))
    have hp1 : p.1 = base (M.F a.1 x) := by
      rw [← letter_of_mem hx, ← hx', ← eval_cons_apply]
      exact (congrArg Subtype.val hp).symm
    have hq1 : q.1 = base (M.F a.1 y) := by
      rw [← letter_of_mem hy, ← hy', ← eval_cons_apply]
      exact (congrArg Subtype.val hq).symm
    have hx2 : a.2 • M.F a.1 x = x := (base.injEq _ _).mp ((congrArg (a.2 • ·) hp1).symm.trans hx')
    have hy2 : a.2 • M.F a.1 y = y := (base.injEq _ _).mp ((congrArg (a.2 • ·) hq1).symm.trans hy')
    exact hM.notMem (!a.1) a.2 _ (M.F_mem _ x hx) _ (M.F_mem _ y hy) (F_ne hx hy hxy)
      (by rwa [hx2, Bool.not_not]) (by rwa [hy2, Bool.not_not])
  · -- the letter before the last is `f`, but it is `f⁻¹` once the last letter is moved to the front
    have e1 : (m ++ [b]) ++ [a] = m ++ [b, a] := by simp
    have h1 := (Shortest.last_two hM (e1 ▸ h) hpq (e1 ▸ hp) (e1 ▸ hq)).1
    have h2 : ∀ r, M.eval ((m ++ [b]) ++ [a]) r = r →
        M.eval ([a] ++ (m ++ [b])) (M.eval [a] r) = M.eval [a] r := fun r hr ↦ by
      have : M.eval ([a] ++ (m ++ [b])) * M.eval [a] = M.eval [a] * M.eval ((m ++ [b]) ++ [a]) := by
        simp only [eval_append]
        group
      exact (DFunLike.congr_fun this r).trans (congrArg (M.eval [a]) hr)
    have hne : M.eval [a] p ≠ M.eval [a] q := (M.eval [a]).injective.ne hpq
    have h3 : b.1 = false := by
      rcases List.eq_nil_or_concat' m with rfl | ⟨m, c, rfl⟩
      · exact (Shortest.last_two hM (l := []) h.rotate hne (h2 p hp) (h2 q hq)).2
      · have e2 : [a] ++ ((m ++ [c]) ++ [b]) = (a :: m) ++ [c, b] := by simp
        exact (Shortest.last_two hM (e2 ▸ h.rotate) hne (e2 ▸ h2 p hp) (e2 ▸ h2 q hq)).2
    exact Bool.noConfusion (h1.symm.trans h3)

/-- The square of a shortest word is not trivial. -/
private theorem Shortest.mul_self_ne_one (h : M.Shortest l) (hM : ∀ e, ∃ x, x ∉ M.D e) :
    M.eval l * M.eval l ≠ 1 := by
  intro hl
  rcases List.eq_nil_or_concat' l with rfl | ⟨m, a, rfl⟩
  · exact h.ne_nil rfl
  obtain ⟨x, hx⟩ := hM a.1
  let p : M.NormalWord := ⟨base (a.2⁻¹ • x), trivial⟩
  have hap : a.2 • p.1 = base x := congrArg base (smul_inv_smul a.2 x)
  obtain ⟨h1, h2⟩ := length_eval h.isChain (p := p) (by simpa [hap] using ⟨id, hx⟩)
  obtain ⟨b, hb⟩ : ∃ b, b ∈ (m ++ [a]).head? := by cases m <;> simp
  have h3 := (length_eval h.isChain (p := M.eval (m ++ [a]) p) (by
    suffices ¬ M.Starts (!a.1) (a.2 • (M.eval (m ++ [a]) p).1) by
      simpa using ⟨this, (h2 b hb).not_inDom_smul⟩
    intro hW
    obtain ⟨h3, h4⟩ := (h2 b hb).eq_and_mem hW
    rw [h3, Bool.not_not] at h4
    cases m with
    | nil =>
      obtain rfl : a = b := by simpa using hb
      revert h3; cases a.1 <;> simp
    | cons c m =>
      obtain rfl : c = b := by simpa using hb
      exact (h.rotate : M.Shortest ([a] ++ (c :: m))).notMem h3 h4)).1
  have h4 : M.eval (m ++ [a]) (M.eval (m ++ [a]) p) = p := DFunLike.congr_fun hl p
  rw [h4, h1, List.length_append, List.length_singleton] at h3
  omega

/-! ### The permutation group generated by the base group and the letter -/

variable (M) in
/-- The group of permutations of the normal words generated by the base group and the letter. -/
private noncomputable def glued : Subgroup (Equiv.Perm M.NormalWord) :=
  Subgroup.closure (Set.range M.rho ∪ {M.letterPerm true})

private theorem rho_mem_glued (g : G) : M.rho g ∈ M.glued :=
  Subgroup.subset_closure (Or.inl ⟨g, rfl⟩)

private theorem letterPerm_mem_glued : M.letterPerm true ∈ M.glued :=
  Subgroup.subset_closure (Or.inr rfl)

private theorem exists_eq_eval {γ : Equiv.Perm M.NormalWord} (h : γ ∈ M.glued) :
    ∃ g l, γ = M.rho g * M.eval l := by
  have hstep : ∀ e g l, M.letterPerm e * (M.rho g * M.eval l) =
      M.rho 1 * M.eval ((e, g) :: l) := fun e g l ↦ by
    rw [eval_cons, map_one, one_mul, mul_assoc]
  induction h using Subgroup.closure_induction_left with
  | one => exact ⟨1, [], by rw [map_one, eval_nil, mul_one]⟩
  | mul_left x hx y hy ih =>
    obtain ⟨g, l, rfl⟩ := ih
    rcases hx with ⟨g', rfl⟩ | rfl
    · exact ⟨g' * g, l, by rw [map_mul, mul_assoc]⟩
    · exact ⟨1, _, hstep true g l⟩
  | inv_mul_cancel x hx y hy ih =>
    obtain ⟨g, l, rfl⟩ := ih
    rcases hx with ⟨g', rfl⟩ | rfl
    · exact ⟨g'⁻¹ * g, l, by rw [map_mul, map_inv, mul_assoc]⟩
    · exact ⟨1, _, hstep false g l⟩

private instance instCountableGlued [Countable G] : Countable M.glued := by
  have : Function.Surjective (fun x : {x : G × List (Bool × G) //
      M.rho x.1 * M.eval x.2 ∈ M.glued} ↦ (⟨_, x.2⟩ : M.glued)) := by
    rintro ⟨γ, hγ⟩
    obtain ⟨g, l, rfl⟩ := exists_eq_eval hγ
    exact ⟨⟨(g, l), hγ⟩, rfl⟩
  exact this.countable

/-- Every element of the glued group is conjugate to one of `G` or to a shortest word. -/
private theorem isConj_rho_or_shortest {γ : Equiv.Perm M.NormalWord} (h : γ ∈ M.glued) :
    (∃ g, IsConj (M.rho g) γ) ∨ ∃ l, M.Shortest l ∧ IsConj (M.eval l) γ := by
  classical
  refine or_iff_not_imp_left.mpr fun h0 ↦ ?_
  have h1 : ∃ n l, l.length = n ∧ IsConj (M.eval l) γ := by
    obtain ⟨g, l, rfl⟩ := exists_eq_eval h
    rcases List.eq_nil_or_concat' l with rfl | ⟨m, a, rfl⟩
    · exact (h0 ⟨g, by rw [eval_nil, mul_one]⟩).elim
    · exact ⟨_, _, rfl, isConj_concat g m a⟩
  obtain ⟨l, hl, hc⟩ := Nat.find_spec h1
  exact ⟨l, ⟨fun g hg ↦ h0 ⟨g, hg.trans hc⟩, fun l' hl' ↦
    hl.trans_le (Nat.find_min' h1 ⟨l', rfl, hl'.trans hc⟩)⟩, hc⟩

private theorem eq_one_or_exists_of_rho_apply {g : G} (h : M.rho g p = p) :
    g = 1 ∨ ∃ x, p.1 = base x ∧ g • x = x := by
  have h1 : g • p.1 = p.1 := congrArg Subtype.val h
  revert h1
  cases p.1 with
  | base x => exact fun h1 ↦ Or.inr ⟨x, rfl, (base.injEq _ _).mp h1⟩
  | cons a e y => exact fun h1 ↦ Or.inl (by simpa using ((cons.injEq _ _ _ _ _ _).mp h1).1)

private theorem rho_injective (hM : ∃ x, x ∉ M.D true) : Function.Injective M.rho := by
  obtain ⟨x, hx⟩ := hM
  refine (injective_iff_map_eq_one _).mpr fun g hg ↦ ?_
  have h1 : M.rho g (M.letterPerm true ⟨base x, trivial⟩) = _ := DFunLike.congr_fun hg _
  rcases eq_one_or_exists_of_rho_apply h1 with h2 | ⟨y, hy, -⟩
  · exact h2
  · have h3 : (M.letterPerm true ⟨base x, trivial⟩).1 = M.push true (base x) :=
      letter_eq_push (y := base x) id hx
    exact Word.noConfusion rfl rfl (heq_of_eq (h3.symm.trans hy))

end Gluing

/-! ### Sharp actions -/

/-- Every nontrivial element fixes at most one point, and none if its square is `1`. -/
private structure IsSharp (G X : Type*) [Group G] [MulAction G X] : Prop where
  eq_one : ∀ g : G, ∀ x y : X, x ≠ y → g • x = x → g • y = y → g = 1
  eq_one_of_mul_self : ∀ g : G, ∀ x : X, g * g = 1 → g • x = x → g = 1

private theorem Gluing.isSharp_glued {M : Gluing G X} (hX : IsSharp G X) (hM : M.Separated)
    (hD : ∀ e, ∃ x, x ∉ M.D e) : IsSharp M.glued M.NormalWord where
  eq_one := by
    rintro ⟨γ, h⟩ p q hpq hp hq
    refine Subtype.ext ?_
    change γ p = p at hp
    change γ q = q at hq
    change γ = 1
    rcases isConj_rho_or_shortest h with ⟨g, hg⟩ | ⟨l, hl, hc⟩
    · obtain ⟨c, rfl⟩ := isConj_iff.mp hg
      have hp1 : M.rho g (c⁻¹ p) = c⁻¹ p := Equiv.Perm.eq_inv_iff_eq.mpr hp
      have hq1 : M.rho g (c⁻¹ q) = c⁻¹ q := Equiv.Perm.eq_inv_iff_eq.mpr hq
      obtain rfl : g = 1 := by
        rcases eq_one_or_exists_of_rho_apply hp1 with h1 | ⟨x, hx, hx'⟩
        · exact h1
        rcases eq_one_or_exists_of_rho_apply hq1 with h1 | ⟨y, hy, hy'⟩
        · exact h1
        exact hX.eq_one g x y (fun h0 ↦ hpq (c⁻¹.injective (Subtype.ext (by rw [hx, hy, h0]))))
          hx' hy'
      rw [map_one, mul_one, mul_inv_cancel]
    · obtain ⟨c, rfl⟩ := isConj_iff.mp hc
      exact (hpq (c⁻¹.injective (hl.eq_of_fixed hM (Equiv.Perm.eq_inv_iff_eq.mpr hp)
        (Equiv.Perm.eq_inv_iff_eq.mpr hq)))).elim
  eq_one_of_mul_self := by
    rintro ⟨γ, h⟩ p hγ hp
    refine Subtype.ext ?_
    replace hγ : γ * γ = 1 := congrArg Subtype.val hγ
    change γ p = p at hp
    change γ = 1
    have hsq : ∀ c δ : Equiv.Perm M.NormalWord, c * δ * c⁻¹ = γ → δ * δ = 1 := by
      rintro c δ rfl
      have h1 : δ * δ = c⁻¹ * (c * δ * c⁻¹ * (c * δ * c⁻¹)) * c := by group
      rw [h1, hγ, mul_one, inv_mul_cancel]
    rcases isConj_rho_or_shortest h with ⟨g, hg⟩ | ⟨l, hl, hc⟩
    · obtain ⟨c, hc⟩ := isConj_iff.mp hg
      obtain rfl : g = 1 := by
        rcases eq_one_or_exists_of_rho_apply (g := g) (p := c⁻¹ p)
          (Equiv.Perm.eq_inv_iff_eq.mpr (by rw [← hc] at hp; exact hp)) with h1 | ⟨x, hx, hx'⟩
        · exact h1
        exact hX.eq_one_of_mul_self g x
          (rho_injective (hD true) (by rw [map_mul, map_one, hsq c _ hc])) hx'
      rw [← hc, map_one, mul_one, mul_inv_cancel]
    · obtain ⟨c, hc⟩ := isConj_iff.mp hc
      exact (hl.mul_self_ne_one hD (hsq c _ hc)).elim

/-- **Extending a sharp action.** Let `G` act sharply on `X`, and let `t` be an involution and `w`
an element of `G` that both move `o`. Suppose that no element of `G` maps `(o, t • o)` to
`(o, w • o)`, and that `w` is an involution or no element of `G` swaps `o` and `w • o`. Then a
larger group acts sharply on a larger set, and one of its elements maps `(o, t • o)` to
`(o, w • o)`. -/
private theorem exists_extension {G X : Type} [Group G] [MulAction G X] [Countable G]
    (hX : IsSharp G X) {o : X} {t w : G} (ht : t * t = 1) (hto : t • o ≠ o) (hwo : w • o ≠ o)
    (htw : ∀ g : G, g • o = o → g • t • o ≠ w • o)
    (hw : w * w = 1 ∨ ∀ g : G, g • o = w • o → g • w • o ≠ o) :
    ∃ (H Y : Type) (_ : Group H) (_ : MulAction H Y) (_ : Countable H) (f : G →* H) (i : X → Y),
      IsSharp H Y ∧ Function.Injective f ∧ Function.Injective i ∧
      (∀ g x, f g • i x = i (g • x)) ∧ ∃ b : H, b • i o = i o ∧ b • i (t • o) = i (w • o) := by
  classical
  let u : Bool → G := fun e ↦ if e then t else w
  have huo : ∀ e, u e • o ≠ o := by rintro (_ | _) <;> assumption
  have hu1 : ∀ e, u e ≠ 1 := fun e h ↦ huo e (by rw [h, one_smul])
  have huu : w * w = 1 → ∀ e, u e * u e = 1 := by rintro h (_ | _) <;> assumption
  have hsq : w * w = 1 → ∀ e x, u e • u e • x = (x : X) := fun h e x ↦ by
    rw [← mul_smul, huu h e, one_smul]
  -- the subgroups `{1, t}` and `{1, w}`, or trivial subgroups if `w` is not an involution
  let S : Bool → Subgroup G := fun e ↦
    { carrier := {s | s = 1 ∨ w * w = 1 ∧ s = u e}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro _ _ (rfl | ⟨h, rfl⟩) (rfl | ⟨h', rfl⟩)
        · exact Or.inl (one_mul 1)
        · exact Or.inr ⟨h', one_mul _⟩
        · exact Or.inr ⟨h, mul_one _⟩
        · exact Or.inl (huu h e)
      inv_mem' := by
        rintro _ (rfl | ⟨h, rfl⟩)
        · exact Or.inl inv_one
        · exact Or.inr ⟨h, inv_eq_of_mul_eq_one_left (huu h e)⟩ }
  have hS1 : ∀ e s, s ∈ S e → s * s = 1 := by
    rintro e _ (rfl | ⟨h, rfl⟩)
    · exact one_mul 1
    · exact huu h e
  choose k hk hk' using fun e ↦ exists_equivariant (X := Word G X) (S e) fun s hs y hy ↦ by
    cases y with
    | base x => exact hX.eq_one_of_mul_self s x (hS1 e s hs) ((base.injEq _ _).mp hy)
    | cons g e' y => simpa using ((cons.injEq _ _ _ _ _ _).mp hy).1
  let M : Gluing G X :=
    { S := S
      D := fun e ↦ {x | x = o ∨ x = u e • o}
      φ := fun e s ↦ if s = 1 then 1 else u !e
      F := fun e x ↦ if x = o then o else u (!e) • o
      k := k
      φ_mem := by
        rintro e _ (rfl | ⟨h, rfl⟩)
        · exact Or.inl (ite_eq_left rfl)
        · exact Or.inr ⟨h, ite_eq_right (hu1 e)⟩
      φ_mul := by
        rintro e _ (rfl | ⟨h, rfl⟩) _ (rfl | ⟨h', rfl⟩)
        · simp
        · simp
        · simp
        · simp [hu1, huu h]
      φ_inv := by
        rintro e _ (rfl | ⟨h, rfl⟩)
        · simp
        · simp [hu1]
      D_smul := by
        rintro e _ (rfl | ⟨h, rfl⟩) _ (rfl | rfl)
        · simp
        · simp
        · exact Or.inr rfl
        · exact Or.inl (hsq h e o)
      F_mem := by
        rintro e _ (rfl | rfl)
        · simp
        · simp [huo]
      F_inv := by
        rintro e _ (rfl | rfl)
        · simp
        · simp [huo]
      F_smul := by
        rintro e _ (rfl | ⟨h, rfl⟩) _ (rfl | rfl)
        · simp
        · simp
        · simp [huo, hu1]
        · simp [huo, hu1, hsq h]
      k_mem := hk
      k_smul := hk' }
  -- an element that maps two points of `{o, u e • o}` into `{o, z}` maps one pair onto the other
  have hpair : ∀ e z, ∀ g : G, ∀ x ∈ M.D e, ∀ y ∈ M.D e, x ≠ y → g • x = o ∨ g • x = z →
      g • y = o ∨ g • y = z → g • o = o ∧ g • u e • o = z ∨ g • o = z ∧ g • u e • o = o := by
    intro e z g x hx y hy hxy hgx hgy
    have hne : g • x ≠ g • y := (MulAction.injective g).ne hxy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hgx with h1 | h1 <;>
      rcases hgy with h2 | h2 <;> first
        | exact absurd rfl hxy
        | exact absurd (h1.trans h2.symm) hne
        | exact Or.inl ⟨h1, h2⟩
        | exact Or.inr ⟨h1, h2⟩
        | exact Or.inl ⟨h2, h1⟩
        | exact Or.inr ⟨h2, h1⟩
  have htwo : ∀ g : G, ¬ (g • o = o ∧ g • t • o = w • o ∨ g • o = w • o ∧ g • t • o = o) := by
    rintro g (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact htw g h1 h2
    · refine htw (g * t) (by rw [mul_smul, h2]) ?_
      rw [mul_smul, ← mul_smul t, ht, one_smul, h1]
  have hM : M.Separated := by
    refine ⟨fun e g x hx y hy hxy hgx hgy ↦ ?_, fun g x hx y hy hxy hgx hgy ↦ ?_⟩
    · have h := hpair e _ g x hx y hy hxy hgx hgy
      cases e with
      | true => exact htwo g h
      | false =>
        refine htwo g⁻¹ ?_
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨inv_smul_eq_iff.mpr h1.symm, inv_smul_eq_iff.mpr h2.symm⟩
        · exact Or.inr ⟨inv_smul_eq_iff.mpr h2.symm, inv_smul_eq_iff.mpr h1.symm⟩
    · rcases hpair false _ g x hx y hy hxy hgx hgy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (hX.eq_one g _ _ (huo false).symm h1 h2)
      · have hww := hw.resolve_right fun h ↦ h g h1 h2
        refine Or.inr ⟨hww, mul_left_cancel (a := w) ?_⟩
        refine (hX.eq_one (w * g) o (w • o) hwo.symm ?_ ?_).trans hww.symm
        · rw [mul_smul, h1]
          exact hsq hww false o
        · rw [mul_smul]
          exact congrArg (w • ·) h2
  have hD : ∀ e, ∃ x, x ∉ M.D e := by
    have h0 : t • o ≠ w • o := by simpa using htw 1 (one_smul G o)
    rintro (_ | _)
    · exact ⟨t • o, not_or.mpr ⟨hto, h0⟩⟩
    · exact ⟨w • o, not_or.mpr ⟨hwo, h0.symm⟩⟩
  refine ⟨M.glued, M.NormalWord, inferInstance, inferInstance, inferInstance,
    M.rho.codRestrict M.glued Gluing.rho_mem_glued, fun x ↦ ⟨base x, trivial⟩,
    Gluing.isSharp_glued hX hM hD,
    fun g g' h ↦ Gluing.rho_injective (hD true) (Subtype.ext_iff.mp h),
    fun x y h ↦ (base.injEq _ _).mp (Subtype.ext_iff.mp h), fun g x ↦ rfl,
    ⟨M.letterPerm true, Gluing.letterPerm_mem_glued⟩, Subtype.ext ?_, Subtype.ext ?_⟩
  · refine (Gluing.letter_of_mem (M := M) (e := true) (Or.inl rfl)).trans (congrArg base ?_)
    exact ite_eq_left rfl
  · refine (Gluing.letter_of_mem (M := M) (e := true) (Or.inr rfl)).trans (congrArg base ?_)
    exact ite_eq_right hto

/-! ### Good subgroups -/

/-- The conditions on a subgroup `A` of `G` and an involution `t` of `G` under which `G` acts
sharply on `G ⧸ A` and `t` moves the coset of `1`. -/
private structure IsGood (G : Type*) [Group G] (A : Subgroup G) (t : G) : Prop where
  mul_self : t * t = 1
  notMem : t ∉ A
  eq_one_of_mul_self : ∀ a ∈ A, a * a = 1 → a = 1
  malnormal : ∀ g ∉ A, ∀ a ∈ A, g⁻¹ * a * g ∈ A → a = 1

private theorem IsSharp.isGood (h : IsSharp G X) {o : X} {t : G} (ht : t * t = 1)
    (hto : t • o ≠ o) : IsGood G (MulAction.stabilizer G o) t where
  mul_self := ht
  notMem := hto
  eq_one_of_mul_self a ha haa := h.eq_one_of_mul_self a o haa ha
  malnormal g hg a ha hga := by
    refine h.eq_one a _ _ hg ?_ ha
    have h1 : (g⁻¹ * a * g) • o = o := hga
    rwa [mul_smul, mul_smul, inv_smul_eq_iff] at h1

private theorem IsGood.isSharp {A : Subgroup G} {t : G} (h : IsGood G A t) :
    IsSharp G (G ⧸ A) := by
  have hmem : ∀ g x : G, g • (x : G ⧸ A) = x → x⁻¹ * g * x ∈ A := fun g x hx ↦ by
    simpa [mul_assoc] using QuotientGroup.eq.mp hx.symm
  have hone : ∀ g x : G, x⁻¹ * g * x = 1 → g = 1 := fun g x hx ↦ by
    simpa [hx] using (by group : g = x * (x⁻¹ * g * x) * x⁻¹)
  refine ⟨fun g x y hxy hx hy ↦ ?_, fun g x hg hx ↦ ?_⟩
  · induction x using QuotientGroup.induction_on with | _ x => ?_
    induction y using QuotientGroup.induction_on with | _ y => ?_
    refine hone g x (h.malnormal (x⁻¹ * y) (fun h0 ↦ hxy (QuotientGroup.eq.mpr h0)) _
      (hmem g x hx) ?_)
    have : (x⁻¹ * y)⁻¹ * (x⁻¹ * g * x) * (x⁻¹ * y) = y⁻¹ * g * y := by group
    rw [this]
    exact hmem g y hy
  · induction x using QuotientGroup.induction_on with | _ x => ?_
    refine hone g x (h.eq_one_of_mul_self _ (hmem g x hx) ?_)
    have : x⁻¹ * g * x * (x⁻¹ * g * x) = x⁻¹ * (g * g) * x := by group
    rw [this, hg, mul_one, inv_mul_cancel]

/-- A countable group with a good subgroup. -/
private structure Stage where
  G : Type
  [group : Group G]
  [countable : Countable G]
  A : Subgroup G
  t : G
  isGood : IsGood G A t

attribute [instance] Stage.group Stage.countable

namespace Stage

/-- An embedding of stages: an injective homomorphism that respects the subgroups and the
involutions. -/
private structure Hom (Z Z' : Stage) where
  toHom : Z.G →* Z'.G
  injective : Function.Injective toHom
  map_t : toHom Z.t = Z'.t
  mem_iff : ∀ g, toHom g ∈ Z'.A ↔ g ∈ Z.A

/-- The identity embedding. -/
private def Hom.id (Z : Stage) : Hom Z Z := ⟨MonoidHom.id _, fun _ _ h ↦ h, rfl, fun _ ↦ Iff.rfl⟩

/-- The composite of two embeddings. -/
private def Hom.comp {Z Z' Z'' : Stage} (b : Hom Z' Z'') (a : Hom Z Z') : Hom Z Z'' :=
  ⟨b.toHom.comp a.toHom, b.injective.comp a.injective, (congrArg b.toHom a.map_t).trans b.map_t,
    fun g ↦ (b.mem_iff _).trans (a.mem_iff g)⟩

/-- The element `v` lies in `A ∪ A t A`. -/
private def Reaches (Z : Stage) (v : Z.G) : Prop :=
  v ∈ Z.A ∨ ∃ a ∈ Z.A, ∃ b ∈ Z.A, v = a * Z.t * b

private theorem Reaches.map {Z Z' : Stage} {v : Z.G} (h : Z.Reaches v) (a : Hom Z Z') :
    Z'.Reaches (a.toHom v) := by
  rcases h with h | ⟨x, hx, y, hy, rfl⟩
  · exact Or.inl ((a.mem_iff v).mpr h)
  · exact Or.inr ⟨_, (a.mem_iff x).mpr hx, _, (a.mem_iff y).mpr hy, by
      rw [map_mul, map_mul, a.map_t]⟩

/-- Every element of a stage lies in `A ∪ A t A` in some larger stage. -/
private theorem exists_reaches (Z : Stage) (v : Z.G) :
    ∃ (Z' : Stage) (a : Hom Z Z'), Z'.Reaches (a.toHom v) := by
  by_cases hv : Z.Reaches v
  · exact ⟨Z, Hom.id Z, hv⟩
  rw [Reaches, not_or] at hv
  let o : Z.G ⧸ Z.A := ((1 : Z.G) : Z.G ⧸ Z.A)
  have ho : ∀ g h : Z.G, g • o = h • o ↔ h⁻¹ * g ∈ Z.A := fun g h ↦ by
    have h1 : ∀ g : Z.G, g • o = (g : Z.G ⧸ Z.A) := fun g ↦ congrArg _ (mul_one g)
    rw [h1, h1, eq_comm, QuotientGroup.eq]
  have ho1 : ∀ g : Z.G, g • o = o ↔ g ∈ Z.A := fun g ↦ by
    simpa using ho g 1
  -- choose an involution `w` in the coset of `v` if there is one
  obtain ⟨w, hwv, hw⟩ : ∃ w : Z.G, w • o = v • o ∧
      (w * w = 1 ∨ ∀ g : Z.G, g • o = w • o → g • w • o ≠ o) := by
    by_cases h : ∃ w : Z.G, w • o = v • o ∧ w * w = 1
    · exact h.imp fun w h ↦ ⟨h.1, Or.inl h.2⟩
    · refine ⟨v, rfl, Or.inr fun g h1 h2 ↦ h ⟨g, h1, ?_⟩⟩
      refine Z.isGood.isSharp.eq_one (g * g) o (v • o) ?_ ?_ ?_
      · exact fun h0 ↦ hv.1 ((ho1 v).mp h0.symm)
      · rw [mul_smul, h1, h2]
      · rw [mul_smul, h2, h1]
  have hto : Z.t • o ≠ o := mt (ho1 _).mp Z.isGood.notMem
  have htw : ∀ g : Z.G, g • o = o → g • Z.t • o ≠ w • o := fun g h1 h2 ↦ by
    refine hv.2 ⟨g, (ho1 g).mp h1, (g * Z.t)⁻¹ * v, ?_, by group⟩
    rw [← ho, ← hwv, ← h2, mul_smul]
  obtain ⟨H, Y, _, _, _, f, i, hY, hf, hi, hfi, b, hb, hb'⟩ :=
    exists_extension Z.isGood.isSharp Z.isGood.mul_self hto (hwv ▸ mt (ho1 _).mp hv.1) htw hw
  have hH : IsGood H (MulAction.stabilizer H (i o)) (f Z.t) :=
    hY.isGood (by rw [← map_mul, Z.isGood.mul_self, map_one]) (by rw [hfi]; exact hi.ne hto)
  refine ⟨⟨H, _, _, hH⟩, ⟨f, hf, rfl, fun g ↦ ?_⟩,
    Or.inr ⟨b, hb, (f Z.t)⁻¹ * b⁻¹ * f v, ?_, by group⟩⟩
  · rw [MulAction.mem_stabilizer_iff, hfi, hi.eq_iff, ho1]
  · rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hfi v, ← hwv, ← hb', inv_smul_smul,
      ← hfi, inv_smul_smul]

/-! ### Unions of chains -/

section Limit

variable (Z : ℕ → Stage) (φ : ∀ n, Hom (Z n) (Z (n + 1)))

/-- The composite embeddings of a chain of stages. -/
private def trans {i j : ℕ} (h : i ≤ j) : Hom (Z i) (Z j) :=
  Nat.leRecOn (motive := fun j ↦ Hom (Z i) (Z j)) h (fun {k} b ↦ (φ k).comp b) (Hom.id _)

private theorem trans_self (i : ℕ) : trans Z φ (le_refl i) = Hom.id _ := Nat.leRecOn_self _

private theorem trans_succ {i j : ℕ} (h : i ≤ j) (h' : i ≤ j + 1) :
    trans Z φ h' = (φ j).comp (trans Z φ h) := Nat.leRecOn_succ h _

private instance instDirectedSystem :
    DirectedSystem (fun n ↦ (Z n).G) (fun _ _ h ↦ (trans Z φ h).toHom) where
  map_self i x := by rw [trans_self]; rfl
  map_map k j i hij hjk x := by
    induction k, hjk using Nat.le_induction with
    | base => rw [trans_self]; rfl
    | succ k hjk ih =>
      rw [trans_succ Z φ hjk, trans_succ Z φ (hij.trans hjk)]
      exact congrArg (φ k).toHom ih

/-- The union of the groups of a chain of stages. -/
private abbrev Limit : Type := DirectLimit (fun n ↦ (Z n).G) (fun _ _ h ↦ (trans Z φ h).toHom)

/-- The union of the subgroups of a chain of stages. -/
private noncomputable def limitSubgroup : Subgroup (Limit Z φ) where
  carrier := {y | DirectLimit.lift _ (fun n (x : (Z n).G) ↦ x ∈ (Z n).A)
    (fun _ _ h x ↦ propext ((trans Z φ h).mem_iff x).symm) y}
  one_mem' := by
    rw [DirectLimit.one_def 0]
    exact one_mem (Z 0).A
  mul_mem' {x y} hx hy := by
    obtain ⟨n, x, y, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ _ x y
    rw [DirectLimit.mul_def]
    exact mul_mem (S := Subgroup (Z n).G) hx hy
  inv_mem' {x} hx := by
    obtain ⟨n, x, rfl⟩ := DirectLimit.exists_eq_mk _ x
    exact inv_mem (S := Subgroup (Z n).G) hx

/-- A chain of stages has a union. -/
private theorem exists_limit :
    ∃ (L : Stage) (ψ : ∀ n, Hom (Z n) L),
      (∀ n x, (ψ (n + 1)).toHom ((φ n).toHom x) = (ψ n).toHom x) ∧
      ∀ y, ∃ n x, y = (ψ n).toHom x := by
  let f : ∀ n, (Z n).G →* Limit Z φ := fun n ↦
    { toFun x := ⟦⟨n, x⟩⟧
      map_one' := (DirectLimit.one_def n).symm
      map_mul' x y :=
        (DirectLimit.mul_def (f := fun _ _ h ↦ (trans Z φ h).toHom) n x y).symm }
  have hf : ∀ {i j : ℕ} (h : i ≤ j) (x : (Z i).G), f j ((trans Z φ h).toHom x) = f i x :=
    fun h x ↦ DirectLimit.mk_apply (f := fun _ _ h ↦ (trans Z φ h).toHom) _ _ x h
  have hinj : ∀ n, Function.Injective (f n) :=
    DirectLimit.mk_injective _ fun _ _ h ↦ (trans Z φ h).injective
  have hsurj : ∀ y : Limit Z φ, ∃ n x, y = f n x := DirectLimit.exists_eq_mk _
  have ht : ∀ n, f n (Z n).t = f 0 (Z 0).t := fun n ↦ by
    rw [← hf (Nat.zero_le n), (trans Z φ (Nat.zero_le n)).map_t]
  have hcount : Countable (Limit Z φ) :=
    Function.Surjective.countable (f := fun x : Σ n, (Z n).G ↦ f x.1 x.2) fun y ↦
      let ⟨n, x, h⟩ := hsurj y
      ⟨⟨n, x⟩, h.symm⟩
  have hgood : IsGood (Limit Z φ) (limitSubgroup Z φ) (f 0 (Z 0).t) := by
    refine ⟨by rw [← map_mul, (Z 0).isGood.mul_self, map_one], (Z 0).isGood.notMem,
      fun a ha haa ↦ ?_, fun g hg a ha hga ↦ ?_⟩
    · obtain ⟨n, a, rfl⟩ := hsurj a
      rw [(Z n).isGood.eq_one_of_mul_self a ha (hinj n (by rw [map_mul, haa, map_one])), map_one]
    · obtain ⟨n, a, g, rfl, rfl⟩ : ∃ n x y, a = f n x ∧ g = f n y :=
        DirectLimit.exists_eq_mk₂ _ a g
      rw [← map_inv, ← map_mul, ← map_mul] at hga
      rw [(Z n).isGood.malnormal g hg a ha hga, map_one]
  refine ⟨⟨Limit Z φ, limitSubgroup Z φ, f 0 (Z 0).t, hgood⟩,
    fun n ↦ ⟨f n, hinj n, ht n, fun _ ↦ Iff.rfl⟩, fun n x ↦ ?_, hsurj⟩
  have h1 := hf (Nat.le_succ n) x
  rwa [trans_succ Z φ (le_refl n), trans_self] at h1

end Limit

/-- Every stage embeds in a larger one in which all its elements lie in `A ∪ A t A`. -/
private theorem exists_forall_reaches (Z : Stage) :
    ∃ (Z' : Stage) (a : Hom Z Z'), ∀ v, Z'.Reaches (a.toHom v) := by
  obtain ⟨e, he⟩ := exists_surjective_nat Z.G
  choose N a ha using exists_reaches
  let c : ℕ → Σ Z' : Stage, Hom Z Z' := fun n ↦ Nat.rec ⟨Z, Hom.id Z⟩
    (fun n c ↦ ⟨N c.1 (c.2.toHom (e n)), (a c.1 (c.2.toHom (e n))).comp c.2⟩) n
  obtain ⟨L, ψ, h1, -⟩ :=
    exists_limit (fun n ↦ (c n).1) fun n ↦ a (c n).1 ((c n).2.toHom (e n))
  have h2 : ∀ n v, (ψ n).toHom ((c n).2.toHom v) = (ψ 0).toHom v := by
    intro n v
    induction n with
    | zero => rfl
    | succ n ih => exact (h1 n _).trans ih
  refine ⟨L, ψ 0, fun v ↦ ?_⟩
  obtain ⟨n, rfl⟩ := he v
  rw [← h2 (n + 1)]
  exact (ha (c n).1 _).map (ψ (n + 1))

/-- Every stage embeds in one with `G = A ∪ A t A`. -/
private theorem exists_eq_union (Z : Stage) : ∃ (L : Stage) (_ : Hom Z L), ∀ v, L.Reaches v := by
  choose N a ha using exists_forall_reaches
  let c : ℕ → Stage := fun n ↦ Nat.rec Z (fun _ Z' ↦ N Z') n
  obtain ⟨L, ψ, h1, h2⟩ := exists_limit c fun n ↦ a (c n)
  refine ⟨L, ψ 0, fun v ↦ ?_⟩
  obtain ⟨n, x, rfl⟩ := h2 v
  rw [← h1]
  exact (ha (c n) x).map (ψ (n + 1))

end Stage

/-! ### The statement and its proof -/

@[expose] public section

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 11.52 (V. D. Mazurov) (not read;
unverified). UnsolvedMath record UM-00700744 (`KOU-11.52`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

A sharply doubly transitive group is an action of `G` on `Ω` in which any two pairs of distinct
points are related by exactly one group element. The set `Ω` must have at least two points: with
fewer there are no such pairs, and the trivial group on one point would be a trivial counterexample.
Faithfulness is automatic once `|Ω| ≥ 2`, since an element fixing two distinct points is the
identity by uniqueness.
-/

/-- **Sharply doubly transitive action.** An action of a group $G$ on a set $\Omega$ is sharply
doubly transitive when for all points $\alpha, \beta, \gamma, \delta \in \Omega$ with
$\alpha \ne \beta$ and $\gamma \ne \delta$ there is exactly one $g \in G$ with
$g \cdot \alpha = \gamma$ and $g \cdot \beta = \delta$. -/
def IsSharplyTwoTransitive (G Ω : Type*) [Group G] [MulAction G Ω] : Prop :=
  ∀ α β γ δ : Ω, α ≠ β → γ ≠ δ → ∃! g : G, g • α = γ ∧ g • β = δ

/-- **Mazurov's question on sharply 2-transitive groups (Kourovka 11.52).** The proposition that a
group $G$ with a sharply doubly transitive action on some set $\Omega$ of two or more points always
has a commutative normal subgroup other than the trivial one. -/
def sharplyTwoTransitiveHasAbelianNormal : Prop :=
  ∀ (G Ω : Type) [Group G] [MulAction G Ω], Nontrivial Ω → IsSharplyTwoTransitive G Ω →
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ ∀ x ∈ N, ∀ y ∈ N, x * y = y * x

end

namespace Stage

variable (Z : Stage)

private theorem mk_one_ne_mk_t : ((1 : Z.G) : Z.G ⧸ Z.A) ≠ (Z.t : Z.G ⧸ Z.A) := fun h ↦
  Z.isGood.notMem (by simpa using QuotientGroup.eq.mp h)

/-- If `G = A ∪ A t A`, then `G` acts sharply 2-transitively on `G ⧸ A`. -/
private theorem isSharplyTwoTransitive (hZ : ∀ v, Z.Reaches v) :
    IsSharplyTwoTransitive Z.G (Z.G ⧸ Z.A) := by
  -- every pair of distinct points is a translate of the pair of the cosets of `1` and `t`
  have key : ∀ α β : Z.G ⧸ Z.A, α ≠ β →
      ∃ g : Z.G, g • ((1 : Z.G) : Z.G ⧸ Z.A) = α ∧ g • (Z.t : Z.G ⧸ Z.A) = β := by
    intro α β hαβ
    induction α using QuotientGroup.induction_on with | _ x => ?_
    induction β using QuotientGroup.induction_on with | _ y => ?_
    rcases hZ (x⁻¹ * y) with h1 | ⟨a, ha, b, hb, h1⟩
    · exact (hαβ (QuotientGroup.eq.mpr h1)).elim
    · refine ⟨x * a, QuotientGroup.eq.mpr ?_, QuotientGroup.eq.mpr ?_⟩
      · simpa using ha
      · rw [eq_mul_of_inv_mul_eq h1]
        simpa [mul_assoc] using hb
  intro α β γ δ hαβ hγδ
  obtain ⟨g, rfl, rfl⟩ := key α β hαβ
  obtain ⟨g', rfl, rfl⟩ := key γ δ hγδ
  refine ⟨g' * g⁻¹, ⟨by rw [mul_smul, inv_smul_smul], by rw [mul_smul, inv_smul_smul]⟩, ?_⟩
  rintro k ⟨h1, h2⟩
  have h3 : g'⁻¹ * (k * g) = 1 := Z.isGood.isSharp.eq_one _ _ _ Z.mk_one_ne_mk_t
    (by rw [mul_smul, mul_smul, h1, inv_smul_smul]) (by rw [mul_smul, mul_smul, h2, inv_smul_smul])
  rw [inv_mul_eq_one.mp h3, mul_inv_cancel_right]

/-- If `G = A ∪ A t A`, then every nontrivial abelian normal subgroup of `G` contains all the
involutions of `G`. -/
private theorem mem_of_mul_self (hZ : ∀ v, Z.Reaches v) {N : Subgroup Z.G} (hN : N.Normal)
    (hN1 : N ≠ ⊥) (hab : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x) {s : Z.G} (hs : s * s = 1) : s ∈ N := by
  have hX := Z.isGood.isSharp
  have hone : ∀ g : Z.G, (∀ x : Z.G ⧸ Z.A, g • x = x) → g = 1 := fun g hg ↦
    hX.eq_one g _ _ Z.mk_one_ne_mk_t (hg _) (hg _)
  obtain ⟨n, hn, z, hz⟩ : ∃ n ∈ N, ∃ z : Z.G ⧸ Z.A, n • z ≠ z := by
    by_contra! h
    exact hN1 ((Subgroup.eq_bot_iff_forall N).mpr fun n hn ↦ hone n (h n hn))
  have htrans : ∀ y : Z.G ⧸ Z.A, ∃ m ∈ N, m • z = y := by
    intro y
    by_cases hy : y = z
    · exact ⟨1, one_mem _, by rw [one_smul, hy]⟩
    obtain ⟨g, ⟨h1, h2⟩, -⟩ := Z.isSharplyTwoTransitive hZ z (n • z) z y hz.symm (Ne.symm hy)
    refine ⟨g * n * g⁻¹, hN.conj_mem n hn g, ?_⟩
    rw [mul_smul, inv_smul_eq_iff.mpr h1.symm, mul_smul, h2]
  have hfree : ∀ m ∈ N, m • z = z → m = 1 := by
    refine fun m hm hmz ↦ hone m fun y ↦ ?_
    obtain ⟨k, hk, rfl⟩ := htrans y
    rw [← mul_smul, hab m hm k hk, mul_smul, hmz]
  obtain ⟨m, hm, hmz⟩ := htrans (s • z)
  have h1 : (m⁻¹ * s) • z = z := by rw [mul_smul, ← hmz, inv_smul_smul]
  have h2 : m⁻¹ * s * (m⁻¹ * s) ∈ N := by
    have h3 : m⁻¹ * s * (m⁻¹ * s) = m⁻¹ * (s * m⁻¹ * s⁻¹) * (s * s) := by group
    rw [h3, hs, mul_one]
    exact mul_mem (inv_mem hm) (hN.conj_mem _ (inv_mem hm) s)
  have h4 := hX.eq_one_of_mul_self _ z (hfree _ h2 (by rw [mul_smul, h1, h1])) h1
  exact inv_mul_eq_one.mp h4 ▸ hm

/-- The first stage: the symmetric group on three letters with the trivial subgroup. -/
private def first : Stage where
  G := Equiv.Perm (Fin 3)
  A := ⊥
  t := Equiv.swap 0 1
  isGood :=
    { mul_self := Equiv.swap_mul_self 0 1
      notMem := by rw [Subgroup.mem_bot]; decide
      eq_one_of_mul_self := fun _ ha _ ↦ Subgroup.mem_bot.mp ha
      malnormal := fun _ _ _ ha _ ↦ Subgroup.mem_bot.mp ha }

end Stage

/--
**A sharply 2-transitive group without nontrivial abelian normal subgroups.** Some group $G$ acts
sharply doubly transitively on a set $\Omega$ with at least two points although the trivial subgroup
is the only commutative normal subgroup of $G$. This settles Kourovka Problem 11.52 in the negative.

Rips, Segev and Tent construct such a group.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved
Problems in Group Theory: The Kourovka Notebook, 21st issue (2026), Archive of Solved Problems,
Problem 11.52 (V. D. Mazurov) (not read; unverified); resolution: E. Rips, Y. Segev and K. Tent,
J. Eur. Math. Soc. 19, no. 10 (2017), 2895-2910.
-/
public theorem sharplyTwoTransitiveHasAbelianNormal_refuted :
    ¬ sharplyTwoTransitiveHasAbelianNormal := by
  intro h
  obtain ⟨L, a, hL⟩ := Stage.exists_eq_union Stage.first
  obtain ⟨f, hf⟩ : ∃ f : Equiv.Perm (Fin 3) →* L.G, Function.Injective f :=
    ⟨a.toHom, a.injective⟩
  obtain ⟨N, hN, hN1, hab⟩ := h L.G (L.G ⧸ L.A) ⟨_, _, L.mk_one_ne_mk_t⟩
    (L.isSharplyTwoTransitive hL)
  have hmem : ∀ i j : Fin 3, f (Equiv.swap i j) ∈ N := fun i j ↦
    L.mem_of_mul_self hL hN hN1 hab (by rw [← map_mul, Equiv.swap_mul_self, map_one])
  have h1 := hab _ (hmem 0 1) _ (hmem 1 2)
  rw [← map_mul, ← map_mul] at h1
  exact absurd (hf h1) (by decide)

end MathlibExt.GroupTheory.SharplyTwoTransitiveAbelianNormalKourovka11Problem52Wanted
