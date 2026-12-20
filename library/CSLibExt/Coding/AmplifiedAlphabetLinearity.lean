/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# Scalar linearity after grouping binary coordinates

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.5, Definition 11.5.1, p. 219; §11.7, Exercise 11.17, p. 232.
-/

@[expose] public section
namespace Cslib.CodingTheory.AmplifiedAlphabet

variable {K E I J D : Type*} [Field K] [Field E] [Algebra K E]

/-- **Grouping coordinates into extension symbols.** Given a field extension $E/K$, identify
$D$-indexed tuples over $K$ with $E$ by a $K$-linear bijection. A slot map assigns each pair
of an output position $j$ and a slot $d$ an input coordinate. At position $j$ encode the
sequence of selected coordinates as an element of $E$. This map is $K$-linear, even if slots
repeat; no assumption of linearity over $E$ is made.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.5, Definition 11.5.1 and the remark after it, p. 219, and
§11.7, Exercise 11.17, p. 232 (ordered binary neighborhoods; general base field here). -/
def group (φ : (D → K) ≃ₗ[K] E) (slot : J → D → I) : (I → K) →ₗ[K] (J → E) where
  toFun x j := φ (fun d ↦ x (slot j d))
  map_add' a b := funext fun j ↦ φ.map_add (fun d ↦ a (slot j d)) (fun d ↦ b (slot j d))
  map_smul' a x := funext fun j ↦ φ.map_smul a (fun d ↦ x (slot j d))

/-- **A single scalar tests extension linearity.** In a field extension $E/K$ generated as a
$K$-algebra by one element $u$, let $C$ be a $K$-linear subspace of words on $J$ over $E$.
There is an $E$-linear code with exactly these words if and only if, for every word of $C$,
multiplying every position by $u$ gives another member of $C$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.7, Exercise 11.17, p. 232 (extension-linearity question;
scalar-generator criterion proved here). -/
theorem generator_test (C : Submodule K (J → E)) (u : E) (hu : Algebra.adjoin K {u} = ⊤) :
    (∃ B : Submodule E (J → E), B.restrictScalars K = C) ↔ ∀ x ∈ C, u • x ∈ C := by
  constructor
  · rintro ⟨B, rfl⟩ x hx
    exact B.smul_mem u hx
  · intro stable
    have allScalars (a : E) (v : J → E) (hv : v ∈ C) : a • v ∈ C := by
      have ha : a ∈ Algebra.adjoin K {u} := by rw [hu]; trivial
      refine Algebra.adjoin_induction (p := fun z _ ↦ ∀ w ∈ C, z • w ∈ C) ?_ ?_ ?_ ?_ ha v hv
      · rintro _ (rfl : _ = u); exact stable
      · intro r w hw
        simpa only [algebraMap_smul] using C.smul_mem r hw
      · intro b c _ _ hb hc w hw
        rw [add_smul]; exact C.add_mem (hb w hw) (hc w hw)
      · intro b c _ _ hb hc w hw
        rw [mul_smul]; exact hb _ (hc w hw)
    let B : Submodule E (J → E) := {
      carrier := C
      zero_mem' := C.zero_mem
      add_mem' := C.add_mem
      smul_mem' := fun a _ hv ↦ allScalars a _ hv }
    exact ⟨B, rfl⟩

private lemma inv_graph_obstruction {F : Type*} [Field F] [CharP F 2] (f : F → F)
    (hf : Function.Involutive f) (hn : ∃ z, f z ≠ z) :
    ¬∃ B : Submodule F (F × F), ∀ x y, (x,y) ∈ B ↔ y = f x := by
  rintro ⟨B,hB⟩
  have hp : ((1 : F), f 1) ∈ B := (hB _ _).2 rfl
  have formula (a : F) : f a = a * f 1 := by
    have h := B.smul_mem a hp
    change (a * 1, a * f 1) ∈ B at h
    rw [mul_one] at h
    exact ((hB _ _).1 h).symm
  have hs : (f 1)^2 = 1 := by rw [sq, ← formula (f 1), hf]
  have hone := sq_eq_one_iff.mp hs
  rw [CharTwo.neg_eq, or_self] at hone
  obtain ⟨z,hz⟩ := hn
  exact hz (by simp [formula z, hone])

/-- **Opposite orderings can destroy linearity over the block alphabet.** Fix a characteristic-two
field $E$ and a binary linear bijection $\phi:\mathbb F_2^2\to E$. Use all binary pairs as
input words. Two output positions each read both coordinates, the first in the original order
and the second in reverse. The resulting pairs of $E$-symbols form a binary linear space,
but are not the words of any $E$-linear subspace of $E^2$. This holds for every such $\phi$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.5, Definition 11.5.1, p. 219; §11.7, Exercise 11.17, p. 232.
The exercise asks for failure of extension-field linearity in an amplified binary code. The
opposite-order two-block counterexample for every binary coordinate bijection is constructed
here. -/
theorem reversed_blocks {F : Type*} [Field F] [CharP F 2] [Algebra (ZMod 2) F]
    (φ : (Bool → ZMod 2) ≃ₗ[ZMod 2] F) :
    let slot (j d : Bool) := if j then !d else d
    let C := (group (K := ZMod 2) (E := F) φ slot).range
    ¬∃ B : Submodule F (Bool → F), B.restrictScalars (ZMod 2) = C := by
  intro slot C
  let flip (x : Bool → ZMod 2) := (fun i ↦ x (!i))
  let f (a : F) := φ (flip (φ.symm a))
  have hinv : Function.Involutive f := fun a ↦ by
    dsimp only [f]; rw [φ.symm_apply_apply]; simp [flip]
  have hne : ∃ a, f a ≠ a := by
    let x (b : Bool) : ZMod 2 := if b then 1 else 0
    refine ⟨φ x, fun he ↦ ?_⟩
    have hv := congrFun (φ.injective (by simpa only [f, φ.symm_apply_apply] using he)) false
    exact (by decide : (1 : ZMod 2) ≠ 0) hv
  intro ⟨B, hB⟩
  have hx (a : F) : (fun b : Bool ↦ if b then f a else a) ∈ B := by
    change _ ∈ B.restrictScalars (ZMod 2); rw [hB]
    refine ⟨φ.symm a, funext fun b ↦ ?_⟩
    cases b <;> simp [group, slot, f, flip]
  have hy (v : Bool → F) (hv : v ∈ B) : v true = f (v false) := by
    change v ∈ B.restrictScalars (ZMod 2) at hv
    rw [hB] at hv
    obtain ⟨w,rfl⟩ := hv
    simp [group,slot,f,flip]
  let g : F × F →ₗ[F] (Bool → F) := {
    toFun z b := if b then z.2 else z.1
    map_add' x y := funext fun b ↦ by cases b <;> rfl
    map_smul' r x := funext fun b ↦ by cases b <;> rfl }
  apply inv_graph_obstruction f hinv hne
  refine ⟨B.comap g, fun a b ↦ ⟨fun hh ↦ ?_, fun eq ↦ ?_⟩⟩
  · exact hy _ hh
  · subst b; exact hx a

end Cslib.CodingTheory.AmplifiedAlphabet
