/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Geometry.SpaceGroups.Catalogue

/-!
# Integer matrices and cocycles on Euclidean space

The action of `3 × 3` integer matrices on `ℝ³` (`toLin`) and on the integer lattice `ℤ³` in it
(`intLattice`), cocycles modulo `ℤ³` (`IsCocycle`), and affine maps that carry such a cocycle to a
row of the catalogue (`IsConjugation`).

## Main results

* `isCocycle_rowCocycle`: the translation parts of a row are a cocycle modulo `ℤ³`.
* `IsConjugation.of_generators`: the conditions of `IsConjugation` follow from those for generators.
* `exists_mirror_isConjugation`: an affine map with linear part of determinant `-1` carries row `i`
  to row `mirrorRow i`.
-/

@[expose] public section

namespace MathlibExt.Geometry.SpaceGroups

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The integer vector $x$ as a point of $\mathbb{R}^3$. -/
noncomputable def toVec (x : IntVec) : ℝ³ := !₂[(x.1 : ℝ), (x.2.1 : ℝ), (x.2.2 : ℝ)]

/-- The linear map $v \mapsto m v$ of $\mathbb{R}^3$ for an integer matrix $m$. -/
noncomputable def toLin (m : IntMat) : ℝ³ →ₗ[ℝ] ℝ³ where
  toFun v := !₂[m.1.1 * v 0 + m.2.1.1 * v 1 + m.2.2.1 * v 2,
    m.1.2.1 * v 0 + m.2.1.2.1 * v 1 + m.2.2.2.1 * v 2,
    m.1.2.2 * v 0 + m.2.1.2.2 * v 1 + m.2.2.2.2 * v 2]
  map_add' v w := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' t v := by
    ext i
    fin_cases i <;> simp <;> ring

/-- The integer lattice $\mathbb{Z}^3$: the additive group of the points of $\mathbb{R}^3$ with
integer coordinates. -/
def intLattice : AddSubgroup ℝ³ where
  carrier := {v | ∀ i, ∃ n : ℤ, v i = n}
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' {v w} hv hw i := by
    obtain ⟨m, hm⟩ := hv i
    obtain ⟨n, hn⟩ := hw i
    exact ⟨m + n, by simp [hm, hn]⟩
  neg_mem' {v} hv i := by
    obtain ⟨m, hm⟩ := hv i
    exact ⟨-m, by simp [hm]⟩

/-- Integer vectors, as points of $\mathbb{R}^3$, lie in the integer lattice. -/
theorem toVec_mem_intLattice (x : IntVec) : toVec x ∈ intLattice := by
  intro i
  fin_cases i
  · exact ⟨x.1, rfl⟩
  · exact ⟨x.2.1, rfl⟩
  · exact ⟨x.2.2, rfl⟩

/-- Every point of the integer lattice is an integer vector. -/
theorem exists_toVec_eq {v : ℝ³} (hv : v ∈ intLattice) : ∃ x, toVec x = v := by
  choose z hz using hv
  refine ⟨(z 0, z 1, z 2), ?_⟩
  ext i
  fin_cases i <;> simp [toVec, hz]

/-- `toVec` is additive. -/
private theorem toVec_add (x y : IntVec) : toVec (x + y) = toVec x + toVec y := by
  ext i
  fin_cases i <;> simp [toVec]

/-- `toVec` commutes with differences. -/
private theorem toVec_sub (x y : IntVec) : toVec (x - y) = toVec x - toVec y := by
  ext i
  fin_cases i <;> simp [toVec]

/-- `toLin m` maps the integer vector $x$ to the integer vector $m x$. -/
theorem toLin_toVec (m : IntMat) (x : IntVec) : toLin m (toVec x) = toVec (mulVec m x) := by
  ext i
  fin_cases i <;> simp [toLin, toVec, mulVec]

/-- $(a b) v = a (b v)$ for integer matrices $a$, $b$ and $v \in \mathbb{R}^3$. -/
theorem toLin_mulMat (a b : IntMat) (v : ℝ³) : toLin (mulMat a b) v = toLin a (toLin b v) := by
  ext i
  fin_cases i <;> simp [toLin, mulMat, mulVec] <;> ring

/-- The identity matrix acts trivially on $\mathbb{R}^3$. -/
theorem toLin_oneMat (v : ℝ³) : toLin oneMat v = v := by
  ext i
  fin_cases i <;> simp [toLin, oneMat]

/-- Integer matrices map the integer lattice into itself. -/
theorem toLin_mem_intLattice (m : IntMat) {v : ℝ³} (hv : v ∈ intLattice) :
    toLin m v ∈ intLattice := by
  obtain ⟨x, rfl⟩ := exists_toVec_eq hv
  rw [toLin_toVec]
  exact toVec_mem_intLattice _

/-- `toVec` is injective. -/
theorem toVec_injective : Function.Injective toVec := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  have h0 := congrArg (fun v : ℝ³ ↦ v 0) h
  have h1 := congrArg (fun v : ℝ³ ↦ v 1) h
  have h2 := congrArg (fun v : ℝ³ ↦ v 2) h
  simp only [toVec, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Int.cast_inj] at h0 h1 h2
  rw [h0, h1, h2]

/-- An integer matrix is determined by its linear map of $\mathbb{R}^3$. -/
theorem toLin_injective : Function.Injective toLin := by
  intro a b h
  have key (x : IntVec) : mulVec a x = mulVec b x :=
    toVec_injective (by rw [← toLin_toVec, ← toLin_toVec, h])
  have h1 := key (1, 0, 0)
  have h2 := key (0, 1, 0)
  have h3 := key (0, 0, 1)
  simp only [mulVec, mul_one, mul_zero, add_zero, zero_add] at h1 h2 h3
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- $\operatorname{adj}(m) (m v) = \det(m) v$ for an integer matrix $m$ and $v \in \mathbb{R}^3$. -/
theorem toLin_adjMat_toLin (m : IntMat) (v : ℝ³) :
    toLin (adjMat m) (toLin m v) = (detMat m : ℝ) • v := by
  ext i
  fin_cases i <;> simp [toLin, adjMat, detMat, detVec] <;> ring

/-- The determinant of the linear map `toLin m` is the determinant of the matrix `m`. -/
theorem det_toLin (m : IntMat) : LinearMap.det (toLin m) = detMat m := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, toLin, detMat, detVec]

/-- The linear automorphism $v \mapsto m v$ of $\mathbb{R}^3$ for an integer matrix $m$ of
determinant $1$ or $-1$. -/
noncomputable def toLinEquiv (m : IntMat) (h : detMat m = 1 ∨ detMat m = -1) : ℝ³ ≃ₗ[ℝ] ℝ³ :=
  (toLin m).equivOfDetNeZero (by
    rw [det_toLin]
    rcases h with h | h <;> simp [h])

/-- Let $m$ be an integer matrix of determinant $1$ or $-1$ and $v \in \mathbb{R}^3$. Then $m v \in
\mathbb{Z}^3$ if and only if $v \in \mathbb{Z}^3$. -/
theorem toLin_mem_intLattice_iff {m : IntMat} (h : detMat m = 1 ∨ detMat m = -1) {v : ℝ³} :
    toLin m v ∈ intLattice ↔ v ∈ intLattice := by
  refine ⟨fun hv ↦ ?_, toLin_mem_intLattice m⟩
  have h1 := toLin_mem_intLattice (adjMat m) hv
  rw [toLin_adjMat_toLin] at h1
  rcases h with h | h
  · simpa [h] using h1
  · simpa [h] using h1

/-- The point $\frac{1}{12} x$ of $\mathbb{R}^3$ for an integer vector $x$. -/
noncomputable def twelfth (x : IntVec) : ℝ³ := (12 : ℝ)⁻¹ • toVec x

/-- `twelfth` is additive. -/
private theorem twelfth_add (x y : IntVec) : twelfth (x + y) = twelfth x + twelfth y := by
  rw [twelfth, toVec_add, smul_add]; rfl

/-- `twelfth` commutes with differences. -/
theorem twelfth_sub (x y : IntVec) : twelfth (x - y) = twelfth x - twelfth y := by
  rw [twelfth, toVec_sub, smul_sub]; rfl

/-- $m (\frac{1}{12} x) = \frac{1}{12} (m x)$ for an integer matrix $m$ and an integer vector $x$.
-/
theorem toLin_twelfth (m : IntMat) (x : IntVec) : toLin m (twelfth x) = twelfth (mulVec m x) := by
  rw [twelfth, map_smul, toLin_toVec]; rfl

/-- If all coordinates of $x$ are divisible by $12$, then $\frac{1}{12} x \in \mathbb{Z}^3$. -/
private theorem twelfth_mem_intLattice {x : IntVec} (hx : TwelveDvd x) :
    twelfth x ∈ intLattice := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := hx
  intro i
  fin_cases i
  · exact ⟨a, by simp [twelfth, toVec, ha]⟩
  · exact ⟨b, by simp [twelfth, toVec, hb]⟩
  · exact ⟨c, by simp [twelfth, toVec, hc]⟩

/-- The scalar product $a \cdot v$ of an integer vector $a$ and a point $v \in \mathbb{R}^3$. -/
def realDot (a : IntVec) (v : ℝ³) : ℝ := a.1 * v 0 + a.2.1 * v 1 + a.2.2 * v 2

/-- The real number $f_0 \cdot x_0 + f_1 \cdot x_1 + f_2 \cdot x_2$, where $f_0$, $f_1$, $f_2$ are
the columns of the integer matrix $f$ and $x$ is a sequence of points of $\mathbb{R}^3$. -/
def realForm (f : IntMat) (x : ℕ → ℝ³) : ℝ :=
  realDot f.1 (x 0) + realDot f.2.1 (x 1) + realDot f.2.2 (x 2)

/-- The scalar product of an integer vector and a point of the integer lattice is an integer. -/
theorem exists_realDot_eq {v : ℝ³} (hv : v ∈ intLattice) (a : IntVec) :
    ∃ n : ℤ, realDot a v = n := by
  obtain ⟨x, rfl⟩ := exists_toVec_eq hv
  exact ⟨dotVec a x, by simp [realDot, toVec, dotVec]⟩

/-- `realForm f` commutes with differences of sequences. -/
theorem realForm_sub (f : IntMat) (x y : ℕ → ℝ³) :
    realForm f (x - y) = realForm f x - realForm f y := by
  simp [realForm, realDot]
  ring

/-- The value of `realForm f` at the sequence of points $\frac{1}{12} y_s$ is $\frac{1}{12}$ times
the value of `intForm f` at the sequence of integer vectors $y_s$. -/
theorem realForm_twelfth (f : IntMat) (y : ℕ → IntVec) :
    realForm f (fun s ↦ twelfth (y s)) = intForm f y / 12 := by
  simp [realForm, realDot, twelfth, toVec, intForm, dotVec]
  ring

/-! ### Cocycles modulo the integer lattice -/

/-- The translation part that the `i`-th row of `rowTable` attaches to the matrix `a`: one twelfth
of the vector `rowNumerator i a`, which is zero if `a` is not in the point group of the row. -/
noncomputable def rowCocycle (i : ℕ) (a : IntMat) : ℝ³ := twelfth (rowNumerator i a)

/-- The function $c$ from integer matrices to $\mathbb{R}^3$ is a cocycle modulo $\mathbb{Z}^3$ on
the list $L$: $a\, c(b) + c(a) - c(a b) \in \mathbb{Z}^3$ for all $a, b \in L$. -/
def IsCocycle (L : List IntMat) (c : IntMat → ℝ³) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, toLin a (c b) + c a - c (mulMat a b) ∈ intLattice

/-- The translation parts of a row `i < 230` form a cocycle modulo $\mathbb{Z}^3$ on its point
group. -/
theorem isCocycle_rowCocycle {i : ℕ} (hi : i < 230) : IsCocycle (rowMatrices i) (rowCocycle i) := by
  intro a ha b hb
  have h := twelfth_mem_intLattice (rowNumerator_mulMat hi ha hb).2
  rwa [twelfth_sub, twelfth_add, ← toLin_twelfth] at h

/-- Let $L$ be a list of integer matrices, $c$ a function from integer matrices to $\mathbb{R}^3$,
$m$ an integer matrix and $w \in \mathbb{R}^3$. This says that $x \mapsto m x + w$ intertwines the
map $x \mapsto a x + c(a)$, for each $a \in L$, with a map of the `j`-th row of `rowTable`, up to an
integer translation, and that $L$ is as long as the point group of the row: the two lists have the
same length, and for each $a \in L$ that point group contains a matrix $b$ with $m a = b m$ and $m\,
c(a) + w - (b w + d(b)) \in \mathbb{Z}^3$, where $d(b)$ is the translation part of $b$ in the row.
-/
structure IsConjugation (L : List IntMat) (c : IntMat → ℝ³) (j : ℕ) (m : IntMat) (w : ℝ³) :
    Prop where
  length_eq : L.length = (rowMatrices j).length
  exists_mem : ∀ a ∈ L, ∃ b ∈ rowMatrices j, mulMat m a = mulMat b m ∧
    toLin m (c a) + w - (toLin b w + rowCocycle j b) ∈ intLattice

/-- A cocycle modulo $\mathbb{Z}^3$ on a list that contains the identity matrix has an integral
value at the identity matrix. -/
theorem IsCocycle.apply_oneMat {L : List IntMat} {c : IntMat → ℝ³} (h : IsCocycle L c)
    (h1 : oneMat ∈ L) : c oneMat ∈ intLattice := by
  have := h _ h1 _ h1
  rwa [toLin_oneMat, show mulMat oneMat oneMat = oneMat from rfl, add_sub_cancel_right] at this

/-- Let $c$ be a cocycle modulo $\mathbb{Z}^3$ on the matrices of an entry $k < 73$ of
`pointGroupTable`, and let $j < 230$ be a row whose point group has the same number of matrices. If
the conditions of `IsConjugation` hold for the generators `generator k s` with $s < 3$, then they
hold for all matrices of the entry. -/
theorem IsConjugation.of_generators {k j : ℕ} (hk : k < 73) (hj : j < 230) {c : IntMat → ℝ³}
    (hc : IsCocycle (pointGroup k) c) {m : IntMat} {w : ℝ³}
    (hlen : (pointGroup k).length = (rowMatrices j).length)
    (h : ∀ s < 3, ∃ b ∈ rowMatrices j, mulMat m (generator k s) = mulMat b m ∧
      toLin m (c (generator k s)) + w - (toLin b w + rowCocycle j b) ∈ intLattice) :
    IsConjugation (pointGroup k) c j m w := by
  refine ⟨hlen, fun a ha ↦ ?_⟩
  obtain ⟨l, hl, rfl⟩ := exists_wordMat_eq hk ha
  clear ha
  suffices wordMat (generator k) l ∈ pointGroup k ∧ ∃ b ∈ rowMatrices j,
      mulMat m (wordMat (generator k) l) = mulMat b m ∧
      toLin m (c (wordMat (generator k) l)) + w - (toLin b w + rowCocycle j b) ∈ intLattice from
    this.2
  induction l with
  | nil =>
    have h1 := oneMat_mem_pointGroup hk
    have h2 := oneMat_mem_pointGroup (groupIndex_lt hj)
    refine ⟨h1, oneMat, h2, ?_, ?_⟩
    · ext <;> simp [wordMat, mulMat, mulVec, oneMat]
    · have := sub_mem (toLin_mem_intLattice m (hc.apply_oneMat h1))
        ((isCocycle_rowCocycle hj).apply_oneMat h2)
      rw [toLin_oneMat, wordMat]
      convert this using 1
      abel
  | cons s l ih =>
    obtain ⟨hs, hl⟩ := List.forall_mem_cons.mp hl
    obtain ⟨hmem, b, hb, he, hd⟩ := ih hl
    obtain ⟨b₁, hb₁, he₁, hd₁⟩ := h s hs
    have hg := generator_mem hk s
    refine ⟨mulMat_mem_pointGroup hk hg hmem, mulMat b₁ b, (rowNumerator_mulMat hj hb₁ hb).1,
      ?_, ?_⟩
    · rw [wordMat, ← mulMat_assoc, he₁, mulMat_assoc, he, mulMat_assoc]
    · have h3 := toLin_mem_intLattice m (hc _ hg _ hmem)
      have h4 := isCocycle_rowCocycle hj _ hb₁ _ hb
      have h5 := add_mem (sub_mem (add_mem (toLin_mem_intLattice b₁ hd) hd₁) h3) h4
      rw [wordMat]
      convert h5 using 1
      simp only [map_add, map_sub, ← toLin_mulMat, he₁]
      abel

/-- For each row `i < 230` there are an integer matrix $m$ of determinant $-1$ and $w \in
\mathbb{R}^3$ such that $x \mapsto m x + w$ carries the maps of row `i` to those of row `mirrorRow
i` up to integer translations, in the sense of `IsConjugation`. -/
theorem exists_mirror_isConjugation {i : ℕ} (hi : i < 230) : ∃ (m : IntMat) (w : ℝ³),
    detMat m = -1 ∧ IsConjugation (rowMatrices i) (rowCocycle i) (mirrorRow i) m w := by
  obtain ⟨m, z, hd, hlen, h⟩ := exists_mirror hi
  refine ⟨m, twelfth z, hd, .of_generators (groupIndex_lt hi) (mirrorRow_lt hi)
    (isCocycle_rowCocycle hi) hlen.symm fun s hs ↦ ?_⟩
  obtain ⟨b, hb, he, hdvd⟩ := h s hs
  refine ⟨b, hb, he, ?_⟩
  have := twelfth_mem_intLattice hdvd
  rwa [twelfth_sub, twelfth_add, twelfth_add, ← toLin_twelfth, ← toLin_twelfth] at this

end MathlibExt.Geometry.SpaceGroups
