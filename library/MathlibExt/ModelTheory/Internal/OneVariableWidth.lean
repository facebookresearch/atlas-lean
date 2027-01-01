/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.Internal.SyllableWidth
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Group

/-! # A width bound for solutions of one-variable equations -/

@[expose] public section

namespace Palette.Internal
variable {r m : ℕ}

/-- `x` if `s` is true, and `x⁻¹` otherwise. -/
def orient (x : F r) (s : Bool) := if s then x else x⁻¹

/-- A reduced word with bounded-width coefficients starting at a signed variable. -/
inductive Tail (x : F r) (m : ℕ) : Bool → F r → Prop
  | last (s : Bool) {c} (hc : size c ≤ m) : Tail x m s (orient x s * c)
  | link (s : Bool) {t c y} (hc : size c ≤ m) (hn : c ≠ 1 ∨ s = t) (h : Tail x m t y) :
      Tail x m s (orient x s * (c * y))

/-- Insert a nonidentity coefficient between two successive signed occurrences. -/
lemma Tail.step {x : F r} (s : Bool) {t c y} (hc : size c ≤ m) (hn : c ≠ 1)
    (h : Tail x m t y) : Tail x m s (orient x s * (c * y)) := Tail.link s hc (Or.inl hn) h

private lemma starts_right {x c : F r} {i} (h : Starts x⁻¹ i) (hc : size c + 1 < size x) :
    Starts (x⁻¹ * c) i := by
  simpa only [mul_inv_rev, inv_inv] using ends_mul (x := c⁻¹) h (by simpa)
private lemma right_cross {x y c : F r} {i j} (hx : Starts x⁻¹ i) (hy : Starts y⁻¹ j)
    (hs : size c + 1 < size y) (h : ¬ Starts (x⁻¹*c*y) i) (hij : i ≠ j) :
    Starts (x⁻¹*c*y)⁻¹ j := by
  have hc := ends_mul hy hs
  let z := x⁻¹ * c * y
  have he : x*z = c*y := by unfold z; group
  have hn : z ≠ 1 := by
    intro hz
    rw [hz, mul_one] at he
    exact hij ((he ▸ hx : Starts (c*y)⁻¹ i).unique hc)
  obtain ⟨k,hk⟩ := starts_of_ne hn
  have hne : i ≠ k := by rintro rfl; exact h hk
  obtain ⟨l,hl⟩ := starts_of_ne (inv_ne_one.mpr hn)
  have hs' : Starts (x*z)⁻¹ l := by
    rw [ends_iff,join hx hk hne]
    obtain ⟨a, ha,rfl⟩ := (ends_iff _ _).mp hl
    exact ⟨a,List.mem_getLast?_append_of_mem_getLast? ha,rfl⟩
  rw [he] at hs'
  exact (hs'.unique hc) ▸ hl

private lemma regular_tail {x : F r} (U : Bool → F r) (I : Bool → Fin r)
    (hu : ∀ s, orient x s = U s * (U (!s))⁻¹)
    (hi : ∀ s, Starts (U s)⁻¹ (I s)) (hd : ∀ s, I s ≠ I (!s))
    (hs : ∀ s, m + 1 < size (U s))
    (hc : ∀ s t c, size c ≤ m → (c ≠ 1 ∨ s ≠ t) → Starts ((U s)⁻¹ * c * U t) (I s))
    {s y} (h : Tail x m s y) : Starts ((U s)⁻¹ * y) (I (!s)) := by
  induction h with
  | @last s c hsize =>
    rw [hu, ← mul_assoc, inv_mul_cancel_left]
    exact starts_right (hi _) ((Nat.add_le_add_right hsize 1).trans_lt (hs _))
  | @link s t c y hsize hn _ ih =>
    rw [hu, ← mul_assoc, inv_mul_cancel_left]
    have h1 : c ≠ 1 ∨ (!s) ≠ t := hn.imp_right (by rintro rfl; simp)
    have he : Starts ((U (!s))⁻¹ * c * U t)⁻¹ (I t) := by
      simpa only [mul_inv_rev, inv_inv, mul_assoc] using
        hc t (!s) c⁻¹ (by simpa) (h1.imp inv_ne_one.mpr Ne.symm)
    have k := (hc (!s) t c hsize h1).mul he ih (hd _)
    simpa only [mul_assoc, mul_inv_cancel_left] using k

private lemma conjugate_tail {x U : F r} {i : Fin r} (D G : Bool → F r)
    (hx : ∀ s, orient x s = D s * U * G s * U⁻¹ * (D (!s))⁻¹)
    (hg : ∀ s, ∃ j, Starts (G s) j ∧ j ≠ i) (hinv : ∀ s, (G s)⁻¹ = G (!s))
    (hd : ∀ s, size (D s) ≤ m) (hi : Starts U⁻¹ i) (hs : 3 * m + 3 < size U)
    {s y} (h : Tail x m s y) :
    ∃ (n : ℕ) (z : F r), Starts z i ∧ U⁻¹ * (D s)⁻¹ * y = G s ^ (n+1) * z := by
  induction h with
  | @last s c hc =>
    refine ⟨0, U⁻¹ * ((D (!s))⁻¹ * c), starts_right hi ?_, ?_⟩
    · have h := size_mul (D (!s))⁻¹ c
      rw [size_inv] at h
      have := hd (!s); omega
    · rw [hx,pow_one]; group
  | @link s t c y hc hn _ ih =>
    obtain ⟨n,z,hz,he⟩ := ih
    let d := (D (!s))⁻¹ * c * D t
    have eq : U⁻¹ * (D s)⁻¹ * (orient x s * (c * y)) =
        G s * ((U⁻¹ * d * U) * (G t ^ (n+1) * z)) := by
      rw [← he, hx]; unfold d; group
    rw [eq]
    by_cases he' : d = 1
    · have hst : t = s := by
        by_contra hts
        have het : t = !s := by cases t <;> cases s <;> simp_all
        unfold d at he'
        rw [het] at he'
        apply hn.resolve_right (Ne.symm hts)
        calc
          c = D (!s) * ((D (!s))⁻¹ * c * D (!s)) * (D (!s))⁻¹ := by group
          _ = 1 := by rw [he']; group
      subst t
      exact ⟨n+1,z,hz,by rw [he',pow_succ' _ (n+1)]; group⟩
    · have hsmall : size d + 1 < size U := by
        have h := size_mul (D (!s))⁻¹ c
        have k := size_mul ((D (!s))⁻¹ * c) (D t)
        rw [size_inv] at h
        have := hd (!s); have := hd t
        unfold d; omega
      have ha : Starts (U⁻¹ * d * U) i := starts_conj hi he' hsmall
      have hb : Starts (U⁻¹ * d * U)⁻¹ i := by
        simpa only [mul_inv_rev,inv_inv,mul_assoc] using
          starts_conj (c := d⁻¹) hi (inv_ne_one.mpr he') (by simpa)
      obtain ⟨j,hj,hij⟩ := hg t
      obtain ⟨k,hk,hik⟩ := hg (!t)
      have hv : Starts (G t ^ (n+1))⁻¹ k := by rw [← inv_pow,hinv]; exact starts_power hk _
      have hy := (starts_power hj n).mul hv hz hik
      exact ⟨0, _, ha.mul hb hy hij.symm, by rw [pow_one]⟩

private lemma conjugate_large {x U : F r} {i : Fin r} (D G : Bool → F r)
    (hx : ∀ s, orient x s = D s * U * G s * U⁻¹ * (D (!s))⁻¹)
    (hg : ∀ s, ∃ j, Starts (G s) j ∧ j ≠ i) (hinv : ∀ s, (G s)⁻¹ = G (!s))
    (hd : ∀ s, size (D s) ≤ m) (hi : Starts U⁻¹ i) (hs : 3 * m + 3 < size U)
    {s y} (h : Tail x m s y) : m < size y := by
  obtain ⟨n,z,hz,he⟩ := conjugate_tail D G hx hg hinv hd hi hs h
  obtain ⟨j,hj,hij⟩ := hg s
  obtain ⟨k,hk,hik⟩ := hg (!s)
  have hv : Starts (G s ^ (n+1))⁻¹ k := by rw [← inv_pow,hinv]; exact starts_power hk _
  have hy := (starts_power hj n).mul hv hz hik
  rw [← he, mul_assoc] at hy
  by_contra! hle
  have hbound := size_mul (D s)⁻¹ y
  rw [size_inv] at hbound
  have := hd s
  exact hij (hy.unique (starts_right hi (by omega)))

private lemma exceptional {x A B c : F r} {i j : Fin r} {e : Bool}
    (hx : orient x e = A * B⁻¹) (ha : Starts A⁻¹ i) (hb : Starts B⁻¹ j) (hne : i ≠ j)
    (sa : 3 * m + 3 < size A) (sb : 3 * m + 3 < size B) (hc : size c ≤ m)
    (hk : ¬ Starts (A⁻¹*c*B) i) {s y} (h : Tail x m s y) : m < size y := by
  let K := A⁻¹ * c * B
  have hj : Starts K⁻¹ j := right_cross ha hb (by omega) hk hne
  obtain ⟨k,hk'⟩ := starts_of_ne (show K ≠ 1 by simpa using hj.ne)
  have hki : k ≠ i := by rintro rfl; exact hk hk'
  let D := fun t : Bool => if t = e then (1 : F r) else c⁻¹
  let G := fun t : Bool => if t = e then K⁻¹ else K
  apply conjugate_large D G _ _ _ _ ha sa h
  · intro t
    by_cases ht : t = e
    · subst t
      simp only [D,G, Bool.not_eq_self, ↓reduceIte, hx,K]
      group
    · have ht' : (!t) = e := by cases e <;> cases t <;> simp_all
      have eq : orient x t = (orient x e)⁻¹ := by rw [← ht']; cases t <;> simp [orient]
      simp only [D,G,ht,ht',↓reduceIte,eq,hx,K]
      group
  · intro t; unfold G; split
    · exact ⟨_,hj,hne.symm⟩
    · exact ⟨_,hk',hki⟩
  · intro t; cases t <;> cases e <;> simp [G]
  · intro t; unfold D; split
    · simp [size,width]
    · simpa

/-- If the width of `x` exceeds `2 * (3 * m + 3) + 1`, then a product of copies of `x` and `x⁻¹` and
coefficients of width at most `m` as in `Tail` has width more than `m`, whatever its length. -/
lemma Tail.large {x y : F r} {s} (h : Tail x m s y) (hx : 2 * (3 * m + 3) + 1 < size x) :
    m < size y := by
  obtain ⟨A,B,i,j,he,ha,hb,hd,sa,sb⟩ := split_large hx
  let U : Bool → F r := fun t => if t then A else B
  let I : Bool → Fin r := fun t => if t then i else j
  have hu : ∀ t, orient x t = U t * (U (!t))⁻¹ := by
    intro t; cases t <;> simp [orient,he,U]
  have hi : ∀ t, Starts (U t)⁻¹ (I t) := by intro t; cases t <;> assumption
  have hne : ∀ t, I t ≠ I (!t) := by intro t; cases t <;> first | exact hd | exact hd.symm
  have hs : ∀ t, 3 * m + 3 < size (U t) := by intro t; cases t <;> first | exact sb | exact sa
  by_cases hl : ∀ a b c, size c ≤ m → (c ≠ 1 ∨ a ≠ b) → Starts ((U a)⁻¹ * c * U b) (I a)
  · have hstart := regular_tail U I hu hi hne (fun t => by have := hs t; omega) hl h
    by_contra! hle
    exact hne s ((starts_right (c := y) (hi s) (by have := hs s; omega)).unique hstart)
  · push Not at hl
    obtain ⟨a,b,c,hc,hn,hbad⟩ := hl
    by_cases hab : b = a
    · subst b
      exact False.elim (hbad (starts_conj (hi a) (hn.resolve_right (by simp))
        (by have := hs a; omega)))
    have hab' : b = !a := by cases a <;> cases b <;> simp_all
    subst b
    exact exceptional (hu a) (hi a) (hi _) (hne a) (hs _) (hs _) hc hbad h

end Palette.Internal
