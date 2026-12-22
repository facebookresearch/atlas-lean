/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.PolarTransform

/-!
# Residue columns at intermediate polar layers

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.2, Proposition 16.5.6(1)–(3) and Lemma 16.5.7, pp. 329–330.
-/

public section

namespace InformationTheory.PolarResidue

open Finset PolarTransform

/-- **Butterflies inside a residue column.** For $j$ processed index bits a column contains
$2^j$ entries. At depth zero copy the input. At the next depth recursively transform the even
and odd rows separately; their entries in row $a$ are siblings and feed `polarBits`. Store its
two outputs at rows $2a$ and $2a+1$, respectively.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.1, equation (16.11), p. 326, and §16.5.2, Proposition
16.5.6(1) and Lemma 16.5.7, pp. 329–330 (the recursion on all positions of a word whose length is
a power of two); the column form is introduced here. -/
@[expose] def butterfly : (j : ℕ) → (Fin (2 ^ j) → Bool) → Fin (2 ^ j) → Bool
  | 0, w => w
  | j + 1, w => fun i ↦
    let branch (b : Fin 2) := butterfly j (fun a ↦ w (finProdFinEquiv (a, b))) i.divNat
    let pair := polarBits (branch 0, branch 1)
    if i.modNat = 0 then pair.1 else pair.2

/-- **Intermediate layer on a whole word.** Write $j$ for the number of processed bits and
$m$ for the number of suffix columns. A word is recorded as $w(c,a)$, at ordinary position
$ma+c$. Apply the $j$ butterfly levels to every column.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.1, equation (16.11), p. 326 (the intermediate word, for a word
whose length is a power of two; §16.5.2, p. 329, groups its positions by residue); the grid form
for any width $m$ is introduced here. -/
@[expose] def layer (j : ℕ) {m : ℕ} (w : Fin m → Fin (2 ^ j) → Bool) : Fin m → Fin (2 ^ j) → Bool :=
  fun c ↦ butterfly j (w c)

/-- **Column locality.** At any depth $j$ and width $m$, two input words agreeing on column
$c<m$ still agree throughout that column after the intermediate polar layer.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.2, Lemma 16.5.7, p. 330 (stated there for words whose length
is a power of two, with a power-of-two number of residue columns); the form for any width $m$ is
proved here. -/
theorem layer_local (j : ℕ) {m : ℕ} (c : Fin m) (v w : Fin m → Fin (2 ^ j) → Bool)
    (h : v c = w c) : layer j v c = layer j w c := congrArg (butterfly j) h

/-- **Sibling residue classes.** At a level with suffix width $m>0$, for $c<m$ and every natural
number $a$, siblings have flat positions $(2a)m+c$ and $(2a+1)m+c$, which lie in the residue
classes $c$ and $m+c$ modulo $2m$. Their common residue class modulo $m$ is the disjoint union of
the preceding residue classes $c$ and $m+c$ modulo $2m$: every natural number $k$ satisfies
$k \equiv c \pmod{m}$ exactly when $k \equiv c$ or $k \equiv m+c \pmod{2m}$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.1, Definition 16.5.1, p. 326, and §16.5.2, Proposition
16.5.6(1) and its proof, pp. 329–330 (the source numbers positions from 1 and takes $m$ a power
of two); the form for any $m>0$ is proved here. -/
theorem sibling_residues {m : ℕ} (c : Fin m) (a k : ℕ) :
    (2 * a * m + c) % (2 * m) = c ∧ ((2 * a + 1) * m + c) % (2 * m) = m + c ∧
    m + (c : ℕ) ≠ c ∧ (k % m = c ↔ k % (2 * m) = c ∨ k % (2 * m) = m + c) := by
  have hc := c.isLt
  have eq₀ : 2 * a * m + c = c + (2 * m) * a := by ring
  have eq₁ : (2 * a + 1) * m + c = (m + c) + (2 * m) * a := by ring
  rw [eq₀, eq₁, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega : c.val < 2 * m), Nat.mod_eq_of_lt (by omega : m + c.val < 2 * m)]
  refine ⟨rfl, rfl, by omega, ?_⟩
  let u := k % (2 * m)
  have hu : u < 2 * m := Nat.mod_lt _ (by omega)
  have hm : u % m = k % m := Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)
  change k % m = c ↔ u = c ∨ u = m + c
  rw [← hm]
  by_cases h : u < m
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ u), Nat.mod_eq_of_lt (by omega : u - m < m)]; omega

/-- **One step from two child columns.** For a word at depth $j+1$ and width $m$, expose a
width-$2m$ input grid by moving the low row bit into the column index. At row $a$ of the
previous layer the columns $c$ and $m+c$ are siblings. The new layer applies `polarBits` to
their entries and places the outputs in column $c$ at rows $2a$ and $2a+1$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5, equation (16.11), p. 326, and Proposition 16.5.6(1), pp.
329–330 (stated there for words whose length is a power of two); the grid form for any width $m$
is proved here. -/
theorem layer_siblings (j : ℕ) {m : ℕ} (w : Fin m → Fin (2 ^ (j + 1)) → Bool)
    (a : Fin (2 ^ j)) (c : Fin m) :
    let old (d : Fin (2 * m)) (u : Fin (2 ^ j)) :=
      w d.modNat (finProdFinEquiv (u, d.divNat))
    let sib (b : Fin 2) := (finProdFinEquiv (b, c) : Fin (2 * m))
    (layer (j + 1) w c (finProdFinEquiv (a, 0)), layer (j + 1) w c (finProdFinEquiv (a, 1))) =
      polarBits (layer j old (sib 0) a, layer j old (sib 1) a) := by
  have fst {k l : ℕ} (u : Fin k) (v : Fin l) : (finProdFinEquiv (u, v)).divNat = u :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (u, v))
  have snd {k l : ℕ} (u : Fin k) (v : Fin l) : (finProdFinEquiv (u, v)).modNat = v :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (u, v))
  dsimp only
  simp only [layer, butterfly, fst, snd, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]

/-- **Finite independent product.** Given one PMF per index of a finite type, give a tuple
mass equal to the product of the corresponding point masses. The value type is finite too.
Using this construction twice permits a different Bernoulli bias at every position.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.1, p. 326, and §16.5.2, Lemma 16.5.7, p. 330 (independent
input bits that all have one Bernoulli law); the product of arbitrary laws is introduced here. -/
@[expose] noncomputable def productLaw {C A : Type*} [Fintype C] [DecidableEq C] [Fintype A]
    (p : C → PMF A) : PMF (C → A) :=
  PMF.ofFintype (fun w ↦ ∏ c, p c (w c)) (by
    rw [← Fintype.prod_sum]
    have h c : ∑ x, p c x = 1 := by simpa only [tsum_fintype] using (p c).tsum_coe
    simp only [h, prod_const_one])

private theorem map_product {C A B : Type*} [Fintype C] [DecidableEq C] [Fintype A] [Fintype B]
    (p : C → PMF A) (f : C → A → B) :
    (productLaw p).map (fun w c ↦ f c (w c)) = productLaw (fun c ↦ (p c).map (f c)) := by
  classical
  ext y
  simp only [productLaw, PMF.map_apply, tsum_fintype, PMF.ofFintype_apply]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun w _ ↦ ?_
  by_cases h : y = fun c ↦ f c (w c)
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨c, hc⟩ : ∃ c, y c ≠ f c (w c) := by simpa only [funext_iff, not_forall] using h
    exact (prod_eq_zero (mem_univ c) (ite_eq_right hc)).symm

/-- **Independent transformed columns.** At depth $j$, take independent input columns with
arbitrary laws $p_c$ on $2^j$ bits. The intermediate word has the product of the transformed
column laws. In particular $p_c$ may be a product of distinct Bernoulli laws; no independence
between two output bits in the same column is asserted.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.2, Proposition 16.5.6(2) and Lemma 16.5.7, pp. 329–330
(stated there for one column against the others, with independent input bits that all have one
Bernoulli law, on a word whose length is a power of two); the product over all columns for
arbitrary column laws is proved here. -/
theorem layer_product (j : ℕ) {m : ℕ} (p : Fin m → PMF (Fin (2 ^ j) → Bool)) :
    (productLaw p).map (layer j) = productLaw (fun c ↦ (p c).map (butterfly j)) :=
  map_product p (fun _ ↦ butterfly j)

/-- **Ordinary independent bits give a product of transformed columns.** Start with a PMF
product on a flat word of length $2^jm$, allowing each bit its own law. Read position $ma+c$
into row $a$ of column $c$ and perform the intermediate transform. The resulting joint law
factors over residues $c$, without postulating any independence of the output.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.2, Proposition 16.5.6(2) and Lemma 16.5.7, pp. 329–330
(stated there for independent input bits that all have one Bernoulli law, on a word whose length
is a power of two); the form with one law per bit and any width $m$ is proved here. -/
theorem independent_bits_layer (j m : ℕ) (p : Fin (2 ^ j * m) → PMF Bool) :
    (productLaw p).map (fun w ↦ layer j (fun c a ↦ w (finProdFinEquiv (a, c)))) =
      productLaw (fun c ↦ (productLaw (fun a ↦ p (finProdFinEquiv (a, c)))).map
        (butterfly j)) := by
  let t : Fin m × Fin (2 ^ j) ≃ Fin (2 ^ j * m) := (Equiv.prodComm _ _).trans finProdFinEquiv
  let e := (t.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry _ _ _)
  rw [← layer_product]
  change (productLaw p).map (layer j ∘ e) = _
  rw [← PMF.map_comp]
  congr 1
  apply PMF.ext; intro z
  obtain ⟨w, rfl⟩ := e.surjective z
  rw [PMF.map_apply, tsum_eq_single w]
  · simp only [ite_true, productLaw, PMF.ofFintype_apply]
    have h := t.prod_comp (fun k ↦ p k (w k))
    rw [Fintype.prod_prod_type] at h
    exact h.symm
  · intro x hx; exact ite_eq_right (fun h ↦ hx (e.injective h.symm))

private theorem split_product {C A : Type*} [Fintype C] [DecidableEq C] [Fintype A]
    (p : C → PMF A) (c : C) :
    (productLaw p).map (Equiv.piSplitAt c (fun _ ↦ A)) =
      prodJoint (p c) (productLaw (fun d : {d // d ≠ c} ↦ p d)) := by
  classical
  let e := Equiv.piSplitAt c (fun _ ↦ A)
  apply PMF.ext; intro z
  obtain ⟨w, rfl⟩ := e.surjective z
  change (PMF.map e _) (e w) = _
  rw [PMF.map_apply, tsum_eq_single w]
  · simp only [ite_true, e, Equiv.piSplitAt_apply, prodJoint_apply, productLaw, PMF.ofFintype_apply]
    exact Fintype.prod_eq_mul_prod_subtype_ne _ _
  · intro x hx; exact ite_eq_right (fun h ↦ hx (e.injective h.symm))

/-- **One column versus its entire complement.** Let the $m$ input columns, each a word of
$2^j$ bits, be independent, column $c$ having law $p_c$, and apply the depth-$j$ butterfly
transform to every column separately. Then output column $c$ and the array of all other output
columns form an independent pair: column $c$ has the image of $p_c$ under the butterfly as its
law, and the other output columns are mutually independent, column $d$ having the image of
$p_d$ as its law.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.2, Proposition 16.5.6(2), pp. 329–330 (stated there for
independent input bits that all have one Bernoulli law, on a word whose length is a power of
two); the form for arbitrary independent column laws and any width $m$ is proved here. -/
theorem column_complement (j : ℕ) {m : ℕ} (p : Fin m → PMF (Fin (2 ^ j) → Bool)) (c : Fin m) :
    ((productLaw p).map (layer j)).map (Equiv.piSplitAt c (fun _ ↦ Fin (2 ^ j) → Bool)) =
      prodJoint ((p c).map (butterfly j))
        (productLaw (fun d : {d // d ≠ c} ↦ (p d).map (butterfly j))) := by
  rw [layer_product, split_product]

private theorem entropy_prod {A B : Type*} [Fintype A] [Fintype B] (p : PMF A) (q : PMF B) :
    shannonEntropy (prodJoint p q) = shannonEntropy p + shannonEntropy q := by
  have hp := p.tsum_coe
  have hq := q.tsum_coe
  rw [tsum_fintype] at hp hq
  have fst : (prodJoint p q).map Prod.fst = p := by
    ext x; rw [PMF.map_fst_apply]; simp only [prodJoint_apply, ← mul_sum, hq, mul_one]
  have snd : (prodJoint p q).map Prod.snd = q := by
    ext x; rw [PMF.map_snd_apply]; simp only [prodJoint_apply, ← sum_mul, hp, one_mul]
  have h := mutualInfo_prodJoint p q
  rw [mutualInfo, finiteMutualInformation_eq, fst, snd] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (Real.log_pos one_lt_two).ne') |>.symm

private theorem map_pair {A B C D : Type*} (p : PMF A) (q : PMF B) (f : A → C) (g : B → D) :
    (prodJoint p q).map (Prod.map f g) = prodJoint (p.map f) (q.map g) := by
  simp [prodJoint, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, Prod.map]

private theorem ignore_other {A B X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (p : PMF A) (q : PMF B) (f : A → X) (g : B → Y) (b : A → Z) :
    finiteConditionalEntropy ((prodJoint p q).map fun z ↦ ((f z.1, g z.2), b z.1)) =
      finiteConditionalEntropy (p.map fun a ↦ (f a, b a)) := by
  let J := p.map fun a ↦ (f a, b a)
  let L := (prodJoint p q).map fun z ↦ ((f z.1, g z.2), b z.1)
  let e : ((X × Z) × Y) ≃ ((X × Y) × Z) :=
    (Equiv.prodAssoc X Z Y).trans ((Equiv.prodCongr (Equiv.refl X) (Equiv.prodComm Z Y)).trans
      (Equiv.prodAssoc X Y Z).symm)
  have joint : shannonEntropy L = shannonEntropy J + shannonEntropy (q.map g) := by
    have he : (prodJoint J (q.map g)).map e = L := by
      rw [← map_pair, PMF.map_comp]; rfl
    rw [← he, shannonEntropy_map_equiv, entropy_prod]
  have marg : L.map Prod.fst = prodJoint (J.map Prod.fst) (q.map g) := by
    rw [show L.map Prod.fst = (prodJoint p q).map (Prod.map f g) from PMF.map_comp _ _ _,
      map_pair]
    simp only [J, PMF.map_comp]; rfl
  have h := shannonEntropy_eq_add_finiteConditionalEntropy L
  rw [joint, marg, entropy_prod] at h
  linarith [shannonEntropy_eq_add_finiteConditionalEntropy J]

/-- **Earlier rows seen in one column.** At target row $a$ and column $c$, column $d$ supplies
all its rows before $a$. It also supplies row $a$ exactly when $d<c$. These are the positions
preceding the target in row-major order on the finite grid.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.2, Proposition 16.5.6(3), pp. 329–330 (the prefix of earlier
flat positions); the grid indexing is introduced here. -/
abbrev Earlier {R m : ℕ} (a : Fin R) (c d : Fin m) := {u : Fin R // u < a ∨ u = a ∧ d < c}

/-- **Flat order equals row-major order.** At width $m$, position $(u,d)$ precedes $(a,c)$
exactly when its flat index $mu+d$ is smaller than $ma+c$. Thus the row and column comparisons
in `Earlier` describe the ordinary numerical prefix, including earlier columns on the same row.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.2, Proposition 16.5.6(3), pp. 329–330 (the prefix of earlier
flat positions); this equivalence with the grid order is proved here. -/
theorem flat_before_iff {R m : ℕ} (a u : Fin R) (c d : Fin m) :
    m * u.val + d.val < m * a.val + c.val ↔ u < a ∨ u = a ∧ d < c := by
  have step {x y : ℕ} (h : x < y) : m * x + m ≤ m * y := by
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left m h
  rcases lt_trichotomy u a with hu | rfl | hu
  · have hx := step hu; have hd := d.isLt; simp [hu]; omega
  · simp
  · have hx := step hu; have hc := c.isLt; simp [hu.ne', hu.not_gt]; omega

/-- **Conditioning on selected earlier positions.** For a grid law $W$ and target $(a,c)$,
record the earlier rows in its own column, then the earlier positions in each other column of
$D$. The result is the target bit's conditional entropy in bits given those two tuples. Taking
$D$ to be all columns records every earlier bit, with no future bit or target bit included.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.2, Proposition 16.5.6(3), pp. 329–330 (conditioning on the
full prefix or on the prefix within a residue class); conditioning on any set $D$ of columns is
introduced here. -/
@[expose] noncomputable def historyEntropy {R m : ℕ} (W : PMF (Fin m → Fin R → Bool))
    (a : Fin R) (c : Fin m) (D : Finset (Fin m)) : ℝ :=
  finiteConditionalEntropy (W.map fun w ↦
    (((fun u : Earlier a c c ↦ w c u), fun d : {d // d ≠ c ∧ d ∈ D} ↦
      fun u : Earlier a c d.val ↦ w d u), w c a))

/-- **Only the target column's past matters.** At depth $j$ with $m$ residue columns, draw
independent input columns from laws $p_c$. For row $a$ and column $c$, conditioning on its
earlier bits and on any collection $D$ of other columns' earlier bits gives exactly the
conditional entropy computed using just the transformed law of column $c$ and its earlier
rows. This includes the full prefix ($D$ universal) and all intermediate conditioning sets.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.2, Proposition 16.5.6(2)–(3), pp. 329–330 (stated there for
the full prefix, with independent input bits that all have one Bernoulli law, on a word whose
length is a power of two); the form for any set $D$ of columns and arbitrary column laws is
proved here. -/
theorem historyEntropy_local (j : ℕ) {m : ℕ} (p : Fin m → PMF (Fin (2 ^ j) → Bool))
    (a : Fin (2 ^ j)) (c : Fin m) (D : Finset (Fin m)) :
    historyEntropy ((productLaw p).map (layer j)) a c D =
      finiteConditionalEntropy (((p c).map (butterfly j)).map fun w ↦
        (fun u : Earlier a c c ↦ w u, w a)) := by
  let W := (productLaw p).map (layer j)
  let e := Equiv.piSplitAt c (fun _ ↦ Fin (2 ^ j) → Bool)
  let loc (w : Fin (2 ^ j) → Bool) (u : Earlier a c c) := w u
  let extObs (v : {d // d ≠ c} → Fin (2 ^ j) → Bool) (d : {d // d ≠ c ∧ d ∈ D})
      (u : Earlier a c d.val) := v ⟨d.val, d.property.1⟩ u
  let b (w : Fin (2 ^ j) → Bool) := w a
  let f (z : (Fin (2 ^ j) → Bool) × ({d // d ≠ c} → Fin (2 ^ j) → Bool)) :=
    ((loc z.1, extObs z.2), b z.1)
  change finiteConditionalEntropy (W.map (f ∘ e)) = _
  rw [← PMF.map_comp, show W.map e = _ from column_complement j p c]
  exact ignore_other _ _ loc extObs b

/-- **Full-prefix entropy from independent input bits.** Give each of the $2^jm$ flat input
positions its own Bernoulli law and draw the bits independently. For the bit at row $a$ in
residue column $c$ after $j$ levels, conditioning on every earlier output has the same entropy
as conditioning on the earlier rows of the one column computed from its input bits alone.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.2, Proposition 16.5.6(2)–(3) and Lemma 16.5.7, pp. 329–330
(stated there for independent input bits that all have one Bernoulli law, on a word whose length
is a power of two); the form with one law per bit and any width $m$ is proved here. -/
theorem flat_prefix_entropy (j m : ℕ) (p : Fin (2 ^ j * m) → PMF Bool)
    (a : Fin (2 ^ j)) (c : Fin m) :
    let W := (productLaw p).map (fun w ↦ layer j (fun d u ↦ w (finProdFinEquiv (u, d))))
    let q := productLaw (fun u ↦ p (finProdFinEquiv (u, c)))
    historyEntropy W a c univ = finiteConditionalEntropy ((q.map (butterfly j)).map fun w ↦
      (fun v : Earlier a c c ↦ w v, w a)) := by
  dsimp only
  rw [independent_bits_layer, ← layer_product, historyEntropy_local]

/-- **Full prefix and merged-block prefix.** Immediately before two width-$m$ sibling
classes merge, the width is $2m$. For independent input columns, the entropy at row $a$ in
column $c$ given its full prefix equals that given its own column's past; it also equals the
entropy given earlier bits from both children of the parent, those congruent to $c$ modulo $m$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.2, Proposition 16.5.6(3), pp. 329–330 (stated there for
independent input bits that all have one Bernoulli law, on a word whose length is a power of
two); the form for arbitrary independent column laws and any width $m$ is proved here. -/
theorem historyEntropy_parent (j m : ℕ) (p : Fin (2 * m) → PMF (Fin (2 ^ j) → Bool))
    (a : Fin (2 ^ j)) (c : Fin (2 * m)) :
    let W := (productLaw p).map (layer j)
    historyEntropy W a c univ = historyEntropy W a c ∅ ∧
      historyEntropy W a c ∅ =
        historyEntropy W a c (univ.filter fun d ↦ d.val % m = c.val % m) := by
  dsimp only
  simp only [historyEntropy_local, and_self]

end InformationTheory.PolarResidue
