/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Faithful integral representations from coloured graphs

Let `r` be a symmetric relation on a set `C` of colours; think of related colours as commuting.
Each colour `c` gives a linear involution `reflection r c` of the functions `C → ℤ`, and the
involutions of related colours commute, so that words in the colours act on `C → ℤ` through the
right-angled Coxeter group of the relation.

* `exists_cancel`: if the product of the reflections of a nonempty word fixes the constant function
  `1`, then the word has two equal letters which are related to all the letters between them. This
  is the word problem of right-angled Coxeter groups, read off from one vector: along a reduced word
  the negative values of the function are exactly those at the letters which can be moved to the
  front.
* `injective_of_path`: let a group `G` act on `C`, preserving the relation, and on a graph whose
  edges are coloured by `C`, preserving the coloured edges. Suppose that each edge can be reversed,
  that two consecutive edges with related colours can be exchanged, and that two consecutive edges
  of the same colour go back and forth. If, in a representation of `G` on `C → ℤ`, each generator
  acts by its translation of functions followed by the product of the reflections along a path from
  a base vertex to its image, and the base vertex has trivial stabiliser, then the representation is
  faithful.
* `exists_injective_generalLinearGroup`: if `C` is finite, then a group with a faithful
  representation on `C → ℤ` embeds in `GL n ℤ` for some `n`.

The graph to have in mind is the one-skeleton of a cube complex: the colour of an edge is the colour
of the hyperplane dual to it, and edges with related colours at a vertex span a square.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.ColouredGraph

variable {C : Type*}

/-! ### Reflections -/

section Reflection

variable (r : C → C → Prop)

open Classical in
/-- **The reflection of a colour.** For a relation $r$ on $C$ and $c \in C$, the linear involution
of the functions $v : C \to \mathbb{Z}$ which changes the sign of $v(c)$, keeps $v(d)$ for every
other $d$ with $r(c, d)$, and replaces $v(d)$ by $v(d) + 2 v(c)$ for all the remaining $d$. -/
noncomputable def reflection (c : C) : (C → ℤ) ≃ₗ[ℤ] (C → ℤ) :=
  .ofInvolutive
    { toFun := fun v d => if d = c then -v c else if r c d then v d else v d + 2 * v c
      map_add' := fun v w => by
        ext d
        simp only [Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun a v => by
        ext d
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
    fun v => by
      ext d
      by_cases h : d = c
      · simp [h]
      · by_cases h' : r c d <;> simp [h, h']

open Classical in
/-- The values of the reflection of $c$ at a function $v$: $-v(c)$ at $c$, $v(d)$ at the other $d$
with $r(c, d)$, and $v(d) + 2 v(c)$ at all the remaining $d$. -/
theorem reflection_apply (c : C) (v : C → ℤ) (d : C) :
    reflection r c v d = if d = c then -v c else if r c d then v d else v d + 2 * v c := rfl

/-- The reflection of a colour is an involution. -/
theorem reflection_mul_self (c : C) : reflection r c * reflection r c = 1 := by
  ext1 v
  exact (reflection r c).left_inv v

variable {r}

/-- If $r$ is symmetric, then the reflections of two related colours commute. -/
theorem reflection_mul_comm (hr : ∀ c d, r c d → r d c) {c d : C} (h : r c d) :
    reflection r c * reflection r d = reflection r d * reflection r c := by
  by_cases hcd : c = d
  · rw [hcd]
  have h' := hr _ _ h
  refine LinearEquiv.ext fun v => ?_
  ext e
  simp only [mul_apply_eq_comp]
  by_cases hc : e = c
  · subst hc
    simp [reflection_apply, hcd, h']
  · by_cases hd : e = d
    · subst hd
      simp [reflection_apply, hc, h]
    · by_cases h₁ : r c e <;> by_cases h₂ : r d e <;>
        simp [reflection_apply, hc, hd, h₁, h₂, h, h', hcd, Ne.symm hcd]
      ring

variable (r)

/-- **The reflections of a word.** The product, in the group of linear automorphisms of
$C \to \mathbb{Z}$, of the reflections of the letters of a word in $C$; the last letter acts
first. -/
noncomputable def wordMap (l : List C) : (C → ℤ) ≃ₗ[ℤ] (C → ℤ) := (l.map (reflection r)).prod

/-- The product of the reflections of the empty word is the identity. -/
@[simp] theorem wordMap_nil : wordMap r [] = 1 := rfl

/-- The first letter of a word acts last. -/
@[simp] theorem wordMap_cons (c : C) (l : List C) :
    wordMap r (c :: l) = reflection r c * wordMap r l := by simp [wordMap]

/-- The product of the reflections of a concatenation is the product of the two products. -/
@[simp] theorem wordMap_append (l m : List C) :
    wordMap r (l ++ m) = wordMap r l * wordMap r m := by simp [wordMap]

/-- A word followed by its reverse acts as the identity. -/
theorem wordMap_mul_reverse (l : List C) : wordMap r l * wordMap r l.reverse = 1 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.reverse_cons, wordMap_append, wordMap_cons, mul_assoc, ← mul_assoc (wordMap r l), ih,
      one_mul, wordMap_cons, wordMap_nil, mul_one, reflection_mul_self]

/-! ### Reduced words -/

/-- The letters which can be moved to the front of a word through related letters. -/
private def Front : List C → C → Prop
  | [], _ => False
  | d :: l, c => c = d ∨ (Front l c ∧ r c d)

private theorem exists_of_front {l : List C} {c : C} (h : Front r l c) :
    ∃ l₁ l₂, l = l₁ ++ c :: l₂ ∧ ∀ d ∈ l₁, r c d := by
  induction l with
  | nil => exact h.elim
  | cons d l ih =>
    rcases h with rfl | ⟨h, hcd⟩
    · exact ⟨[], l, rfl, by simp⟩
    · obtain ⟨l₁, l₂, rfl, h₁⟩ := ih h
      exact ⟨d :: l₁, l₂, rfl, by simpa [hcd] using h₁⟩

/-- No letter can be moved next to an equal letter behind it. -/
private def Reduced : List C → Prop
  | [] => True
  | d :: l => ¬ Front r l d ∧ Reduced l

private theorem exists_of_not_reduced {l : List C} (h : ¬ Reduced r l) :
    ∃ l₁ c l₂ l₃, l = l₁ ++ c :: l₂ ++ c :: l₃ ∧ ∀ d ∈ l₂, r c d := by
  induction l with
  | nil => exact (h trivial).elim
  | cons d l ih =>
    by_cases hd : Front r l d
    · obtain ⟨l₁, l₂, rfl, h₁⟩ := exists_of_front r hd
      exact ⟨[], d, l₁, l₂, by simp, h₁⟩
    · obtain ⟨l₁, c, l₂, l₃, rfl, h'⟩ := ih (fun h' => h ⟨hd, h'⟩)
      exact ⟨d :: l₁, c, l₂, l₃, by simp, h'⟩

/-- What is known of the image `v` of the constant function `1` under a reduced word whose letters
that can be moved to the front form the set `D`. -/
private structure Signs (v : C → ℤ) (D : C → Prop) : Prop where
  neg : ∀ c, D c → v c < 0
  pos : ∀ c, ¬ D c → 0 < v c
  comm : ∀ c d, D c → D d → c ≠ d → r c d
  add : ∀ c d, D c → ¬ D d → ¬ r c d → 0 < v c + v d

private theorem signs_wordMap (hr : ∀ c d, r c d → r d c) {l : List C} (hl : Reduced r l) :
    Signs r (wordMap r l 1) (Front r l) := by
  induction l with
  | nil => exact ⟨fun _ h => h.elim, fun _ _ => by simp, fun _ _ h => h.elim, fun _ _ h => h.elim⟩
  | cons d l ih =>
    obtain ⟨hd, hl⟩ := hl
    obtain ⟨neg, pos, comm, add⟩ := ih hl
    have hpd := pos d hd
    rw [wordMap_cons, mul_apply_eq_comp]
    set v := wordMap r l 1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro c (rfl | ⟨h, hcd⟩)
      · simpa [reflection_apply] using hpd
      · have hne : c ≠ d := fun e => hd (e ▸ h)
        simpa [reflection_apply, hne, hr _ _ hcd] using neg c h
    · intro c hc
      have hne : c ≠ d := fun e => hc (Or.inl e)
      by_cases hdc : r d c
      · have h : ¬ Front r l c := fun h => hc (Or.inr ⟨h, hr _ _ hdc⟩)
        simpa [reflection_apply, hne, hdc] using pos c h
      · simp only [reflection_apply, hne, hdc, ite_false]
        by_cases h : Front r l c
        · have := add c d h hd (fun h' => hdc (hr _ _ h'))
          omega
        · have := pos c h
          omega
    · rintro c e (rfl | ⟨hc, hcd⟩) (rfl | ⟨he, hed⟩) hne
      · exact (hne rfl).elim
      · exact hr _ _ hed
      · exact hcd
      · exact comm c e hc he hne
    · rintro c e (rfl | ⟨hc, hcd⟩) he hce
      · have hne : e ≠ c := fun h => he (Or.inl h)
        simp only [reflection_apply, hne, hce, ite_false, ite_true]
        by_cases h : Front r l e
        · have := add e c h hd (fun h' => hce (hr _ _ h'))
          omega
        · have := pos e h
          omega
      · have hne : e ≠ d := fun h => hce (h ▸ hcd)
        have hcne : c ≠ d := fun h => hd (h ▸ hc)
        simp only [reflection_apply, hne, hcne, hr _ _ hcd, ite_false, ite_true]
        by_cases hde : r d e
        · have h : ¬ Front r l e := fun h => he (Or.inr ⟨h, hr _ _ hde⟩)
          simpa [hde] using add c e hc h hce
        · by_cases h : Front r l e
          · have hne' : c ≠ e := fun h' => he (h' ▸ Or.inr ⟨hc, hcd⟩)
            exact (hce (comm c e hc h hne')).elim
          · have := add c e hc h hce
            simp only [hde, ite_false]
            omega

variable {r}

/-- **Cancellation in a word which fixes the constant function $1$.** Let $r$ be a symmetric
relation on $C$. If the product of the reflections of a nonempty word in $C$ fixes the constant
function $1$, then the word contains two equal letters $c$ such that every letter $d$ between them
satisfies $r(c, d)$. -/
theorem exists_cancel (hr : ∀ c d, r c d → r d c) {l : List C} (hl : l ≠ [])
    (h : wordMap r l 1 = 1) :
    ∃ l₁ c l₂ l₃, l = l₁ ++ c :: l₂ ++ c :: l₃ ∧ ∀ d ∈ l₂, r c d := by
  refine exists_of_not_reduced r fun hred => ?_
  obtain ⟨d, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  have := (signs_wordMap r hr hred).neg d (Or.inl rfl)
  rw [h] at this
  simp at this

private theorem wordMap_cancel (hr : ∀ c d, r c d → r d c) {c : C} {l₂ : List C}
    (h : ∀ d ∈ l₂, r c d) (l₁ l₃ : List C) :
    wordMap r (l₁ ++ c :: l₂ ++ c :: l₃) = wordMap r (l₁ ++ (l₂ ++ l₃)) := by
  have key : reflection r c * wordMap r l₂ * reflection r c = wordMap r l₂ := by
    induction l₂ with
    | nil => simp [reflection_mul_self]
    | cons d l ih =>
      rw [wordMap_cons, ← mul_assoc, reflection_mul_comm hr (h d (by simp)), mul_assoc, mul_assoc,
        ← mul_assoc (reflection r c), ih fun e he => h e (by simp [he])]
  simp only [wordMap_append, wordMap_cons, mul_assoc] at key ⊢
  rw [← mul_assoc (wordMap r l₂), ← mul_assoc (reflection r c), key]

end Reflection

/-! ### Paths in a coloured graph -/

section Path

variable {V : Type*}

/-- **Coloured paths.** For a graph with vertex set $V$ and edges coloured by $C$, where
`step u c v` means that there is an edge of colour $c$ from $u$ to $v$, the proposition
`ColouredPath step l u v` says that there is a path from $u$ to $v$ whose successive edges have the
colours in the list $l$. -/
inductive ColouredPath (step : V → C → V → Prop) : List C → V → V → Prop
  /-- The path without edges. -/
  | nil (u : V) : ColouredPath step [] u u
  /-- An edge followed by a path. -/
  | cons {c : C} {l : List C} {u v w : V} :
      step u c v → ColouredPath step l v w → ColouredPath step (c :: l) u w

namespace ColouredPath

variable {step : V → C → V → Prop}

/-- Two paths which meet can be joined, and their lists of colours are concatenated. -/
theorem append {l m : List C} {u v w : V} (h : ColouredPath step l u v)
    (h' : ColouredPath step m v w) : ColouredPath step (l ++ m) u w := by
  induction h with
  | nil => exact h'
  | cons hs _ ih => exact .cons hs (ih h')

private theorem split {l m : List C} {u w : V} (h : ColouredPath step (l ++ m) u w) :
    ∃ v, ColouredPath step l u v ∧ ColouredPath step m v w := by
  induction l generalizing u with
  | nil => exact ⟨u, .nil u, h⟩
  | cons c l ih =>
    cases h with
    | cons hs h =>
      obtain ⟨v, h₁, h₂⟩ := ih h
      exact ⟨v, .cons hs h₁, h₂⟩

private theorem reverse (hsymm : ∀ u c v, step u c v → step v c u) {l : List C} {u v : V}
    (h : ColouredPath step l u v) : ColouredPath step l.reverse v u := by
  induction h with
  | nil u => exact .nil u
  | cons hs _ ih =>
    rw [List.reverse_cons]
    exact ih.append (.cons (hsymm _ _ _ hs) (.nil _))

variable {r : C → C → Prop}

private theorem cancel (hback : ∀ u c v w, step u c v → step v c w → w = u)
    (hswap : ∀ u c v d w, step u c v → step v d w → r c d → ∃ v', step u d v' ∧ step v' c w)
    {c : C} {l m : List C} (hl : ∀ d ∈ l, r c d) {u w : V}
    (h : ColouredPath step (c :: l ++ c :: m) u w) : ColouredPath step (l ++ m) u w := by
  induction l generalizing u with
  | nil =>
    cases h with
    | cons h₁ h =>
      cases h with
      | cons h₂ h => exact hback _ _ _ _ h₁ h₂ ▸ h
  | cons d l ih =>
    cases h with
    | cons h₁ h =>
      cases h with
      | cons h₂ h =>
        obtain ⟨v', h₃, h₄⟩ := hswap _ _ _ _ _ h₁ h₂ (hl d (by simp))
        exact .cons h₃ (ih (fun e he => hl e (by simp [he])) (.cons h₄ h))

/-- **A path with trivial word is closed.** Let $r$ be a symmetric relation on the colours of a
graph such that two consecutive edges of the same colour go back to the vertex they started from,
and two consecutive edges with related colours $c$, $d$ can be replaced by two consecutive edges
with the same ends and with colours $d$, $c$. If the product of the reflections of the colours of a
path fixes the constant function $1$, then the path ends where it starts. -/
theorem eq_of_wordMap (hr : ∀ c d, r c d → r d c)
    (hback : ∀ u c v w, step u c v → step v c w → w = u)
    (hswap : ∀ u c v d w, step u c v → step v d w → r c d → ∃ v', step u d v' ∧ step v' c w)
    {l : List C} {u w : V} (h : ColouredPath step l u w) (hw : wordMap r l 1 = 1) : u = w := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    subst hn
    by_cases hl : l = []
    · subst hl
      cases h
      rfl
    · obtain ⟨l₁, c, l₂, l₃, rfl, hc⟩ := exists_cancel hr hl hw
      rw [wordMap_cancel hr hc] at hw
      rw [List.append_assoc] at h
      obtain ⟨v, h₁, h₂⟩ := h.split
      exact ih _ (by simp) (h₁.append (h₂.cancel hback hswap hc)) hw rfl

end ColouredPath

end Path

/-! ### The representation -/

section Representation

variable {G : Type*} [Group G] (act : G →* Equiv.Perm C)

/-- **Translation of functions.** For an action of a group $G$ on $C$, the action of $G$ on the
functions $v : C \to \mathbb{Z}$ by linear automorphisms: $(g v)(c) = v(g^{-1} c)$. -/
def translation : G →* ((C → ℤ) ≃ₗ[ℤ] (C → ℤ)) where
  toFun g := LinearEquiv.funCongrLeft ℤ ℤ (act g⁻¹)
  map_one' := by
    refine LinearEquiv.ext fun v => ?_
    ext c
    simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  map_mul' g h := by
    refine LinearEquiv.ext fun v => ?_
    ext c
    simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]

/-- The value of the translate of $v$ by $g$ at $c$ is $v(g^{-1} c)$. -/
theorem translation_apply (g : G) (v : C → ℤ) (c : C) :
    translation act g v c = v (act g⁻¹ c) := rfl

variable {r : C → C → Prop} {act}

private theorem translation_mul_wordMap (hact : ∀ g c d, r (act g c) (act g d) ↔ r c d) (g : G)
    (l : List C) :
    translation act g * wordMap r l = wordMap r (l.map (act g)) * translation act g := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have key : translation act g * reflection r c = reflection r (act g c) * translation act g := by
      classical
      refine LinearEquiv.ext fun v => ?_
      ext d
      have h₁ : act g⁻¹ d = c ↔ d = act g c := by rw [map_inv, Equiv.Perm.inv_eq_iff_eq]
      have h₂ : r c (act g⁻¹ d) ↔ r (act g c) d := by
        rw [← hact g]
        simp
      simp only [mul_apply_eq_comp, translation_apply, reflection_apply, h₁, h₂]
      simp
    rw [List.map_cons, wordMap_cons, wordMap_cons, ← mul_assoc, key, mul_assoc, ih, mul_assoc]

/-- **Products of words and translations.** If $r$ is invariant under the action of $G$ on $C$, then
$(s_l g)(s_m h) = s_{l \cdot gm}\, gh$, where $s_l$ is the product of the reflections of the word
$l$, and $g m$ is the word $m$ moved by $g$. -/
theorem wordMap_mul_translation_mul (hact : ∀ g c d, r (act g c) (act g d) ↔ r c d)
    (l m : List C) (g h : G) :
    wordMap r l * translation act g * (wordMap r m * translation act h) =
      wordMap r (l ++ m.map (act g)) * translation act (g * h) := by
  rw [mul_assoc, ← mul_assoc (translation act g), translation_mul_wordMap hact, wordMap_append,
    map_mul]
  simp only [mul_assoc]

/-- **Faithfulness from paths.** Let a group $G$ act on the vertices and on the colours of a graph
with coloured edges, and let $r$ be a symmetric $G$-invariant relation on the colours. Suppose that
$G$ respects the coloured edges, that each edge can be reversed, that two consecutive edges of the
same colour go back to the vertex they started from, and that two consecutive edges with related
colours $c$, $d$ can be replaced by two consecutive edges with the same ends and with colours $d$,
$c$. Let $o$ be a vertex with trivial stabiliser, and let $f$ be a representation of $G$ on the
functions $C \to \mathbb{Z}$ such that, for each $s$ in a generating set, $f(s)$ is the translation
by $s$ followed by the product of the reflections of the colours of some path from $o$ to $s o$.
Then $f$ is injective. -/
theorem injective_of_path {V : Type*} [MulAction G V] {step : V → C → V → Prop}
    (hr : ∀ c d, r c d → r d c) (hact : ∀ g c d, r (act g c) (act g d) ↔ r c d)
    (hstep : ∀ (g : G) u c v, step u c v → step (g • u) (act g c) (g • v))
    (hsymm : ∀ u c v, step u c v → step v c u)
    (hback : ∀ u c v w, step u c v → step v c w → w = u)
    (hswap : ∀ u c v d w, step u c v → step v d w → r c d → ∃ v', step u d v' ∧ step v' c w)
    {S : Set G} (hS : Subgroup.closure S = ⊤) (o : V) (ho : ∀ g : G, g • o = o → g = 1)
    (f : G →* ((C → ℤ) ≃ₗ[ℤ] (C → ℤ)))
    (hf : ∀ s ∈ S, ∃ l, ColouredPath step l o (s • o) ∧ f s = wordMap r l * translation act s) :
    Function.Injective f := by
  have hmap : ∀ (g : G) {l u v}, ColouredPath step l u v →
      ColouredPath step (l.map (act g)) (g • u) (g • v) := by
    intro g l u v h
    induction h with
    | nil u => exact .nil _
    | cons hs _ ih => exact .cons (hstep _ _ _ _ hs) ih
  have key : ∀ g, ∃ l, ColouredPath step l o (g • o) ∧ f g = wordMap r l * translation act g := by
    intro g
    have hg : g ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem s hs => exact hf s hs
    | one => exact ⟨[], by simpa using ColouredPath.nil o, by simp⟩
    | mul g h _ _ ihg ihh =>
      obtain ⟨l, hl, hg⟩ := ihg
      obtain ⟨m, hm, hh⟩ := ihh
      refine ⟨l ++ m.map (act g), hl.append ?_, ?_⟩
      · rw [mul_smul]
        exact hmap g hm
      · rw [map_mul, hg, hh, wordMap_mul_translation_mul hact]
    | inv g _ ih =>
      obtain ⟨l, hl, hg⟩ := ih
      refine ⟨(l.map (act g⁻¹)).reverse, by simpa using (hmap g⁻¹ hl).reverse hsymm, ?_⟩
      rw [map_inv, hg, inv_eq_iff_mul_eq_one, wordMap_mul_translation_mul hact, mul_inv_cancel,
        map_one, mul_one, wordMap_append]
      have : (l.map (act g⁻¹)).reverse.map (act g) = l.reverse := by
        simp [← List.map_reverse, Function.comp_def]
      rw [this, wordMap_mul_reverse]
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨l, hl, h⟩ := key g
  refine ho g (hl.eq_of_wordMap hr hback hswap ?_).symm
  have := congrArg (fun φ : (C → ℤ) ≃ₗ[ℤ] (C → ℤ) => φ 1) (h.symm.trans hg)
  exact this

/-- **Integral linearity from a faithful action on functions.** If a group $G$ acts faithfully on
the functions $C \to \mathbb{Z}$ by linear automorphisms and $C$ is finite, then $G$ embeds in
$\mathrm{GL}_n(\mathbb{Z})$ for some natural number $n$. -/
theorem exists_injective_generalLinearGroup [Finite C] (f : G →* ((C → ℤ) ≃ₗ[ℤ] (C → ℤ)))
    (hf : Function.Injective f) :
    ∃ n : ℕ, ∃ f : G →* Matrix.GeneralLinearGroup (Fin n) ℤ, Function.Injective f := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin C
  have := Fintype.ofFinite C
  let φ : ((C → ℤ) ≃ₗ[ℤ] (C → ℤ)) ≃* Matrix.GeneralLinearGroup (Fin n) ℤ :=
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ (C → ℤ)).symm.trans
      Matrix.GeneralLinearGroup.toLin.symm).trans
        (Units.mapEquiv (Matrix.reindexAlgEquiv ℤ ℤ e).toMulEquiv)
  exact ⟨n, φ.toMonoidHom.comp f, φ.injective.comp hf⟩

end Representation

end MathlibExt.GroupTheory.ColouredGraph
