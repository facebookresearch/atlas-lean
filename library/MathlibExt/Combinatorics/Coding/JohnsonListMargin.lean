/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.ListDecoding
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Alphabet-free list size from an agreement margin

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.5(3)–(4), p. 152, asks for at most $n$ words with
a one-coordinate margin. The arbitrary integer margin, finite criterion and sharpness example
are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.Coding.ListDecoding

open Finset
variable {A : Type*} [DecidableEq A] {n d e h : ℕ}

/-- **A finite integer test for lists of size at most length divided by margin.** Fix a finite
length-$n$ code over an alphabet with decidable equality, with pairwise Hamming distance at
least $d\le n$. Fix $e\le n$ and a positive integer $h$. Write $t=\max\{n-e,0\}$ for the
required agreements and $D=\max\{n-d,0\}$ for the largest allowed pairwise agreement. If
$t>D$ and $nD+h\max\{t-D,0\}\le t^2$, every radius-$e$ ball contains at most
$\lfloor n/h\rfloor$ words of the code.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.5(3)–(4), p. 152, asks for the one-coordinate
margin bound $L\le n$. The integer condition yielding $L\le\lfloor n/h\rfloor$ for positive $h$
is proved here. -/
theorem list_of_integer_margin (C : Finset (Fin n → A)) (hd : d ≤ n) (he : e ≤ n) (hh : 0 < h)
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (hpos : n - d < n - e)
    (hgap : n * (n - d) + h * ((n - e) - (n - d)) ≤ (n - e) ^ 2) :
    IsListDecodable C e (n / h) := by
  intro y
  let S := C.filter fun x ↦ hammingDist y x ≤ e
  let t := n - e
  let D := n - d
  have hp : 0 < t - D := Nat.sub_pos_of_lt hpos
  have hg : n * D < t ^ 2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos hh hp)) hgap
  have hj := johnson_bound S y he hd
    (fun a ha b hb hab ↦ hsep a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
    (fun _ hm ↦ (mem_filter.mp hm).2) hg
  change S.card * (t ^ 2 - n * D) ≤ n * (t - D) at hj
  apply (Nat.le_div_iff_mul_le hh).2
  apply Nat.le_of_mul_le_mul_right (c := t - D) _ hp
  calc S.card * h * (t - D) = S.card * (h * (t - D)) := Nat.mul_assoc ..
       _ ≤ S.card * (t ^ 2 - n * D) := Nat.mul_le_mul_left _ (by dsimp [t,D] at *; omega)
       _ ≤ _ := hj

/-- **Extra agreements below the alphabet-free Johnson radius.** Suppose the distinct words
in a finite length-$n$ code over an alphabet with decidable equality differ at $d$ or more
positions, with $d\le n$. Let $h\ge1$ be a natural number. At any natural radius $e$ with
$e+h+\sqrt{n(n-d)}\le n$ in the reals, the list size is at most $\lfloor n/h\rfloor$.
In particular a margin of one whole coordinate gives at most $n$ words in every list,
independently of the alphabet size.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.5(3)–(4), p. 152 (the source takes $h=1$). -/
theorem list_of_sqrt_margin (C : Finset (Fin n → A)) (hd : d ≤ n) (hh : 0 < h)
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (hslack : (e : ℝ) + h + Real.sqrt (n * ((n : ℝ) - d)) ≤ n) :
    IsListDecodable C e (n / h) := by
  have hy := Real.sqrt_nonneg (n * ((n : ℝ) - d))
  have hsum : e + h ≤ n := by exact_mod_cast (by linarith : (e : ℝ) + h ≤ n)
  have he : e ≤ n := by omega
  let t := n - e
  let D := n - d
  have ht : (t : ℝ) = (n : ℝ) - e := Nat.cast_sub he
  have hD : (D : ℝ) = (n : ℝ) - d := Nat.cast_sub hd
  have htn : t ≤ n := Nat.sub_le ..
  have hs : (Real.sqrt (n * ((n : ℝ) - d))) ^ 2 = (n : ℝ) * D := by
    rw [hD]
    exact Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hd)))
  have hroot : Real.sqrt (n * ((n : ℝ) - d)) ≤ (t : ℝ) - h := by linarith
  have hsq := sq_le_sq' (by linarith : -((t : ℝ) - h) ≤ Real.sqrt (n * ((n : ℝ) - d))) hroot
  rw [hs] at hsq
  have hpos : D < t := by
    by_contra! hn
    have hnear := Nat.mul_le_mul htn hn
    have hH : (0 : ℝ) < h := by exact_mod_cast hh
    have hT : (h : ℝ) ≤ t := by linarith
    have hlarge : (t : ℝ) * t ≤ n * D := by exact_mod_cast hnear
    nlinarith [mul_pos hH (show 0 < 2 * (t : ℝ) - h by linarith)]
  apply list_of_integer_margin C hd he hh hsep hpos
  have hth : h ≤ t := by dsimp [t]; omega
  have hsmall : (h : ℝ) * h ≤ h * t :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hth) (by positivity)
  change n * D + h * (t - D) ≤ t ^ 2
  have hfin : (n : ℝ) * D + h * ((t : ℝ) - D) ≤ (t : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg h (α := ℝ)) (Nat.cast_nonneg D (α := ℝ))]
  exact_mod_cast (by simpa only [← Nat.cast_sub hpos.le] using hfin :
    (n : ℝ) * D + h * ((t - D : ℕ) : ℝ) ≤ (t : ℝ) ^ 2)

/-- **Constant words attain the margin bound.** Fix positive integers $q,h$. Index $qh$
coordinates by pairs $(a,i)$, with $q$ possible letters $a$ and $h$ copies of each. The $q$
constant words have pairwise distance $qh$. From the center with entry $a$ at $(a,i)$,
every constant word has exactly $h$ agreements and distance $\max\{qh-h,0\}$. Thus the
list at that distance contains all $q$ words, attaining the bound $qh/h$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.5(3)–(4), p. 152 (list-size estimate;
sharpness family proved here). -/
theorem constant_words_attain (q h : ℕ) (hq : 0 < q) (hh : 0 < h) :
    let word (a : Fin q) := fun _ : Fin q × Fin h ↦ a
    let C := (univ : Finset (Fin q)).image word
    let y := fun i : Fin q × Fin h ↦ i.1
    C.card = q ∧ (∀ a b, a ≠ b → hammingDist (word a) (word b) = q * h) ∧
      (∀ w ∈ C, hammingDist y w = q * h - h) ∧
      (C.filter fun w ↦ hammingDist y w ≤ q * h - h).card = q := by
  intro word C y
  have hinj : Function.Injective word := fun _ _ he ↦ congrFun he (⟨0,hq⟩, ⟨0,hh⟩)
  have hc : C.card = q := by simp [C, card_image_of_injective _ hinj]
  have hag (a : Fin q) : (univ.filter fun i : Fin q × Fin h ↦ y i = word a i).card = h := by
    have H : (univ.filter fun i : Fin q × Fin h ↦ y i = word a i) = {a} ×ˢ univ := by
      ext ⟨i,j⟩
      simp [y, word, eq_comm]
    simp [H]
  have hall (w) (hw : w ∈ C) : hammingDist y w = q * h - h := by
    obtain ⟨a, _, rfl⟩ := mem_image.mp hw
    have hs := univ.card_filter_add_card_filter_not (fun i ↦ y i = word a i)
    rw [hag, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hs
    change h + hammingDist y (word a) = q * h at hs
    omega
  refine ⟨hc, fun a b hab ↦ ?_, hall, ?_⟩
  · simp [word, hammingDist, hab]
  · rwa [filter_true_of_mem (fun w hw ↦ (hall w hw).le)]

end MathlibExt.Combinatorics.Coding.ListDecoding
