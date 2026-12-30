/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpaceGroups.LatticeAction

/-!
# Cocycles on the point groups of the catalogue

`exists_isConjugation`: for every cocycle modulo `ℤ³` on one of the 73 groups of `pointGroupTable`,
there is an affine map with linear part an integer matrix of determinant `1` that carries the
cocycle to one of the 230 rows of `rowTable`.
-/

@[expose] public section

namespace MathlibExt.Geometry.SpaceGroups

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Integral linear forms in the translation parts of three generators -/

/-- The integers, as an additive subgroup of the real numbers. -/
private abbrev realInts : AddSubgroup ℝ := (Int.castAddHom ℝ).range

/-- The scalar product of an integer vector and a point of the integer lattice is an integer. -/
private theorem realDot_mem {v : ℝ³} (hv : v ∈ intLattice) (a : IntVec) :
    realDot a v ∈ realInts := by
  obtain ⟨n, hn⟩ := exists_realDot_eq hv a
  exact ⟨n, hn.symm⟩

/-- Three integer matrices, seen as the coordinates of a function that maps a sequence of points $x$
of $\mathbb{R}^3$ to a point of $\mathbb{R}^3$: the coordinates are the values at $x$ of `realForm`
for the three matrices. -/
private abbrev FormVec := IntMat × IntMat × IntMat

/-- The value of a `FormVec` at a sequence of points of $\mathbb{R}^3$. -/
private noncomputable def FormVec.eval (e : FormVec) (x : ℕ → ℝ³) : ℝ³ :=
  !₂[realForm e.1 x, realForm e.2.1 x, realForm e.2.2 x]

/-- The combination $a_0 e_0 + a_1 e_1 + a_2 e_2$ of the three matrices of `e` with the coordinates
of `a` as coefficients. -/
private def combine (a : IntVec) (e : FormVec) : IntMat := a.1 • e.1 + a.2.1 • e.2.1 + a.2.2 • e.2.2

/-- The `FormVec` whose value is `m` times the value of `e` (`eval_leftMul`). -/
private def leftMul (m : IntMat) (e : FormVec) : FormVec :=
  (combine (m.1.1, m.2.1.1, m.2.2.1) e, combine (m.1.2.1, m.2.1.2.1, m.2.2.2.1) e,
    combine (m.1.2.2, m.2.1.2.2, m.2.2.2.2) e)

/-- The three multiples of the matrix `f` by the coordinates of `a`. -/
private def outer (a : IntVec) (f : IntMat) : FormVec := (a.1 • f, a.2.1 • f, a.2.2 • f)

/-- The `FormVec` whose value at a sequence `x` is `x s` if `s < 3` (`eval_variable`). -/
private def variableForm (s : ℕ) : FormVec :=
  let f (a : IntVec) : IntMat := if s = 0 then (a, 0, 0) else if s = 1 then (0, a, 0) else (0, 0, a)
  (f (1, 0, 0), f (0, 1, 0), f (0, 0, 1))

/-- `realForm` is additive in the matrix. -/
private theorem realForm_add (f f' : IntMat) (x : ℕ → ℝ³) :
    realForm (f + f') x = realForm f x + realForm f' x := by
  simp [realForm, realDot]
  ring

/-- `realForm` commutes with integer multiples of the matrix. -/
private theorem realForm_smul (n : ℤ) (f : IntMat) (x : ℕ → ℝ³) :
    realForm (n • f) x = n * realForm f x := by
  simp [realForm, realDot]
  ring

/-- `realForm` vanishes for the zero matrix. -/
private theorem realForm_zero (x : ℕ → ℝ³) : realForm 0 x = 0 := by
  simp [realForm, realDot]

/-- The value of `realForm` for `combine a e` is the scalar product of `a` and the value of `e`. -/
private theorem eval_combine (a : IntVec) (e : FormVec) (x : ℕ → ℝ³) :
    realForm (combine a e) x = realDot a (e.eval x) := by
  simp only [combine, realForm_add, realForm_smul]
  rfl

/-- `FormVec.eval` is additive. -/
private theorem FormVec.eval_add (e e' : FormVec) (x : ℕ → ℝ³) :
    FormVec.eval (e + e') x = e.eval x + e'.eval x := by
  ext i
  fin_cases i <;> simp [FormVec.eval, realForm_add]

/-- `FormVec.eval` commutes with integer multiples. -/
private theorem FormVec.eval_smul (n : ℤ) (e : FormVec) (x : ℕ → ℝ³) :
    FormVec.eval (n • e) x = (n : ℝ) • e.eval x := by
  ext i
  fin_cases i
  · exact realForm_smul n e.1 x
  · exact realForm_smul n e.2.1 x
  · exact realForm_smul n e.2.2 x

/-- The value of the zero `FormVec` is zero. -/
private theorem FormVec.eval_zero (x : ℕ → ℝ³) : FormVec.eval 0 x = 0 := by
  ext i
  fin_cases i <;> simp [FormVec.eval, realForm_zero]

/-- The value of `leftMul m e` is `m` times the value of `e`. -/
private theorem eval_leftMul (m : IntMat) (e : FormVec) (x : ℕ → ℝ³) :
    FormVec.eval (leftMul m e) x = toLin m (e.eval x) := by
  ext i
  fin_cases i <;> simp [FormVec.eval, leftMul, eval_combine, toLin, realDot]

/-- If the value of `realForm f` at `x` is an integer, the value of `outer a f` at `x` lies in the
integer lattice. -/
private theorem eval_outer (a : IntVec) (f : IntMat) (x : ℕ → ℝ³) (h : realForm f x ∈ realInts) :
    FormVec.eval (outer a f) x ∈ intLattice := by
  obtain ⟨n, hn⟩ := h
  have aux (b : ℤ) : ∃ m : ℤ, realForm (b • f) x = m :=
    ⟨b * n, by rw [realForm_smul, ← hn, Int.cast_mul]; rfl⟩
  intro i
  fin_cases i
  · exact aux a.1
  · exact aux a.2.1
  · exact aux a.2.2

/-- The value of `variableForm s` at `x` is `x s`, for `s < 3`. -/
private theorem eval_variable {s : ℕ} (hs : s < 3) (x : ℕ → ℝ³) :
    FormVec.eval (variableForm s) x = x s := by
  ext i
  interval_cases s <;> fin_cases i <;> simp [variableForm, FormVec.eval, realForm, realDot]

/-! ### Relators -/

/-- For a list $s_1, \dots, s_n$ of indices, the `FormVec` that is $0$ for the empty list and
$g_{s_1} e + x_{s_1}$ otherwise, where $e$ is the one of $s_2, \dots, s_n$ and $x_s$ stands for
`variableForm s`. -/
private def wordForm (g : ℕ → IntMat) : List ℕ → FormVec
  | [] => 0
  | s :: w => leftMul (g s) (wordForm g w) + variableForm s

/-- Let $c$ be a cocycle modulo $\mathbb{Z}^3$ on the `k`-th entry of `pointGroupTable`, and let $a$
be the product of the generators along a list of indices less than $3$. Then $a$ belongs to the
entry, and $c(a)$ differs by an integer vector from the value of `wordForm` at the values of $c$ on
the generators. -/
private theorem sub_eval_wordForm_mem {k : ℕ} (hk : k < 73) {c : IntMat → ℝ³}
    (hc : IsCocycle (pointGroup k) c) (w : List ℕ) (hw : ∀ s ∈ w, s < 3) :
    wordMat (generator k) w ∈ pointGroup k ∧ c (wordMat (generator k) w) -
      (wordForm (generator k) w).eval (fun s ↦ c (generator k s)) ∈ intLattice := by
  induction w with
  | nil =>
    refine ⟨oneMat_mem_pointGroup hk, ?_⟩
    rw [wordMat, wordForm, FormVec.eval_zero, sub_zero]
    exact hc.apply_oneMat (oneMat_mem_pointGroup hk)
  | cons s w ih =>
    rw [List.forall_mem_cons] at hw
    obtain ⟨h1, h2⟩ := ih hw.2
    have hg := generator_mem hk s
    refine ⟨mulMat_mem_pointGroup hk hg h1, ?_⟩
    rw [wordMat, wordForm, FormVec.eval_add, eval_leftMul, eval_variable hw.1]
    have h := sub_mem (toLin_mem_intLattice (generator k s) h2) (hc _ hg _ h1)
    rw [map_sub] at h
    convert h using 1
    abel

/-- A number $d$, an integer matrix $f$ seen as the linear form `realForm f` in the translation
parts $x_0, x_1, x_2$ of three generators, three integer vectors $u_0, u_1, u_2$, and a list of
pairs of a word in the generators and an integer vector. -/
private abbrev Invariant := ℕ × IntMat × (IntVec × IntVec × IntVec) × List (List ℕ × IntVec)

/-- The check of an `Invariant` $(d, f, u, l)$ for the `k`-th entry of `pointGroupTable`: $d$ is
positive; each word in $l$ consists of indices less than $3$, and the product of the generators
along it is the identity matrix; and $d f$ is the sum over $l$ of the combinations of `wordForm` of
the word with the coordinates of the vector. -/
private def invariantOK (k : ℕ) (e : Invariant) : Bool :=
  decide (0 < e.1) &&
    (e.2.2.2.all fun p ↦ p.1.all (decide <| · < 3) && wordMat (generator k) p.1 == oneMat) &&
      (e.1 : ℤ) • e.2.1 ==
        (e.2.2.2.map fun p ↦ combine p.2 (wordForm (generator k) p.1)).sum

/-- If an `Invariant` $(d, f, u, l)$ passes `invariantOK`, and $c$ is a cocycle modulo
$\mathbb{Z}^3$ on the entry, then $d$ times the value of $f$ at the values of $c$ on the generators
is an integer. -/
private theorem mul_eval_mem {k : ℕ} (hk : k < 73) {c : IntMat → ℝ³}
    (hc : IsCocycle (pointGroup k) c) {e : Invariant} (he : invariantOK k e = true) :
    (e.1 : ℝ) * realForm e.2.1 (fun s ↦ c (generator k s)) ∈ realInts := by
  simp only [invariantOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at he
  have h := realForm_smul (e.1 : ℤ) e.2.1 fun s ↦ c (generator k s)
  rw [Int.cast_natCast] at h
  rw [← h, he.2]
  have hl := he.1.2
  generalize e.2.2.2 = l at hl
  induction l with
  | nil =>
    rw [List.map_nil, List.sum_nil, realForm_zero]
    exact zero_mem _
  | cons p l ih =>
    rw [List.forall_mem_cons] at hl
    rw [List.map_cons, List.sum_cons, realForm_add, eval_combine]
    refine add_mem (realDot_mem ?_ _) (ih hl.2)
    have h1 := (sub_eval_wordForm_mem hk hc p.1 hl.1.1).2
    rw [hl.1.2] at h1
    have h2 := sub_mem (hc.apply_oneMat (oneMat_mem_pointGroup hk)) h1
    rwa [sub_sub_cancel] at h2

/-! ### Splitting -/

/-- For an `Invariant` $(d, f, u, l)$, the `FormVec` with value $f(x) u_s$, where $u_s$ is $u_2$ for
$s > 2$. -/
private def Invariant.remainder (p : Invariant) (s : ℕ) : FormVec :=
  outer (if s = 0 then p.2.2.1.1 else if s = 1 then p.2.2.1.2.1 else p.2.2.1.2.2) p.2.1

/-- The check that $N x_s = e - g_s e + N \sum_p f_p(x) u_{p,s}$, as an identity between linear
functions of $x_0, x_1, x_2$, where $g_s$ is `generator k s` and the sum runs over the members
$(d_p, f_p, u_p, l_p)$ of the list `l`. -/
private def splitOK (k N : ℕ) (e : FormVec) (l : List Invariant) (s : ℕ) : Bool :=
  let a := (N : ℤ) • variableForm s
  let b := e - leftMul (generator k s) e + (N : ℤ) • (l.map (·.remainder s)).sum
  a.1 == b.1 && a.2.1 == b.2.1 && a.2.2 == b.2.2

/-- Suppose that `splitOK` holds for $N > 0$ and $s < 3$, and that the forms $f_p$ of the list have
integral values at $x$. Let $v$ be $\frac{1}{N}$ times the value of $e$ at $x$. Then $x_s - (v - g_s
v) \in \mathbb{Z}^3$. -/
private theorem sub_mem_of_splitOK {k N s : ℕ} (hN : 0 < N) (hs : s < 3) {e : FormVec}
    {l : List Invariant} (h : splitOK k N e l s = true) (x : ℕ → ℝ³)
    (hx : ∀ p ∈ l, realForm p.2.1 x ∈ realInts) :
    x s - ((N : ℝ)⁻¹ • e.eval x - toLin (generator k s) ((N : ℝ)⁻¹ • e.eval x)) ∈ intLattice := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  simp only [splitOK, Bool.and_eq_true, beq_iff_eq] at h
  replace h := congrArg (fun e ↦ FormVec.eval e x) (Prod.ext h.1.1 (Prod.ext h.1.2 h.2))
  have hsub (a b : FormVec) : FormVec.eval (a - b) x = a.eval x - b.eval x := by
    rw [eq_sub_iff_add_eq, ← FormVec.eval_add, sub_add_cancel]
  simp only [FormVec.eval_smul, FormVec.eval_add, hsub, eval_leftMul, eval_variable hs,
    Int.cast_natCast] at h
  have hl : FormVec.eval (l.map (·.remainder s)).sum x ∈ intLattice := by
    clear h
    induction l with
    | nil =>
      rw [List.map_nil, List.sum_nil, FormVec.eval_zero]
      exact zero_mem _
    | cons p l ih =>
      rw [List.forall_mem_cons] at hx
      rw [List.map_cons, List.sum_cons, FormVec.eval_add]
      exact add_mem (eval_outer _ _ _ hx.1) (ih hx.2)
  convert hl using 1
  apply smul_right_injective ℝ³ hN'
  dsimp only
  rw [map_smul, ← smul_sub, smul_sub, smul_inv_smul₀ hN', h, add_sub_cancel_left]

/-! ### Values of the invariants -/

/-- All lists $j_1, \dots, j_n$ with $0 \le j_i < d_i$, where $d_1, \dots, d_n$ are the numbers of
the members of a list of `Invariant`s. -/
private def residueLists : List Invariant → List (List ℕ)
  | [] => [[]]
  | p :: l => (List.range p.1).flatMap fun j ↦ (residueLists l).map (j :: ·)

/-- The values of the forms $f_1, \dots, f_n$ of a list of `Invariant`s at $x$ are $j_1 / d_1,
\dots, j_n / d_n$ up to integers, and the list of the $j_i$ has length $n$. -/
private def HasResidues (x : ℕ → ℝ³) : List Invariant → List ℕ → Prop
  | [], [] => True
  | p :: l, j :: js => realForm p.2.1 x - j / (p.1 : ℝ) ∈ realInts ∧ HasResidues x l js
  | _, _ => False

/-- If $n > 0$ and $n a$ is an integer, then $a - j / n$ is an integer for some natural number $j <
n$. -/
private theorem exists_residue {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : (n : ℝ) * a ∈ realInts) :
    ∃ j < n, a - j / (n : ℝ) ∈ realInts := by
  obtain ⟨z, hz⟩ := ha
  have hz : (z : ℝ) = n * a := hz
  have hn₀ : (0 : ℤ) < n := by exact_mod_cast hn
  have h0 := Int.emod_nonneg z hn₀.ne'
  have h1 := Int.emod_lt_of_pos z hn₀
  refine ⟨(z % n).toNat, by omega, z / n, ?_⟩
  have h2 : (((z % n).toNat : ℕ) : ℝ) = ((z % n : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h0
  have h3 : ((z % n : ℤ) : ℝ) + n * ((z / n : ℤ) : ℝ) = z := by
    exact_mod_cast Int.emod_add_mul_ediv z n
  have hn' : (n : ℝ) ≠ 0 := by positivity
  change ((z / n : ℤ) : ℝ) = _
  rw [h2]
  field_simp
  linarith

/-- If $d_i > 0$ and $d_i f_i(x)$ is an integer for every member of a list of `Invariant`s, then
`HasResidues` holds for one of the lists of `residueLists`. -/
private theorem exists_hasResidues {x : ℕ → ℝ³} (l : List Invariant)
    (hl : ∀ p ∈ l, 0 < p.1 ∧ (p.1 : ℝ) * realForm p.2.1 x ∈ realInts) :
    ∃ js ∈ residueLists l, HasResidues x l js := by
  induction l with
  | nil => exact ⟨[], by simp [residueLists], trivial⟩
  | cons p l ih =>
    rw [List.forall_mem_cons] at hl
    obtain ⟨js, hjs, h⟩ := ih hl.2
    obtain ⟨j, hj, h'⟩ := exists_residue hl.1.1 hl.1.2
    exact ⟨j :: js, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_map.mpr
      ⟨js, hjs, rfl⟩⟩, h', h⟩

/-- The check that $d_i F_i - 12 j_i$ is divisible by $12 d_i$ for every member of a list of
`Invariant`s, where $F_i$ is the value of `intForm` for $f_i$ at $y$, and that the list of the $j_i$
has the length of that list. -/
private def residuesOK (y : ℕ → IntVec) : List Invariant → List ℕ → Bool
  | [], [] => true
  | p :: l, j :: js => (p.1 * intForm p.2.1 y - 12 * j) % (12 * p.1) == 0 && residuesOK y l js
  | _, _ => false

/-- Let `l` be a list of `Invariant`s with positive numbers $d_i$. If `HasResidues x l js` and
`residuesOK y l js` hold, then every form of `l` has an integral value at the sequence of points
$x_s - \frac{1}{12} y_s$. -/
private theorem eval_sub_mem {x : ℕ → ℝ³} {y : ℕ → IntVec} (l : List Invariant)
    (js : List ℕ) (hl : ∀ p ∈ l, 0 < p.1) (hx : HasResidues x l js)
    (hy : residuesOK y l js = true) :
    ∀ p ∈ l, realForm p.2.1 (x - fun s ↦ twelfth (y s)) ∈ realInts := by
  induction l generalizing js with
  | nil => simp
  | cons p l ih =>
    cases js with
    | nil => simp [residuesOK] at hy
    | cons j js =>
      rw [residuesOK, Bool.and_eq_true, beq_iff_eq] at hy
      rw [HasResidues] at hx
      rw [List.forall_mem_cons] at hl ⊢
      refine ⟨?_, ih js hl.2 hx.2 hy.2⟩
      obtain ⟨u, hu⟩ := hx.1
      obtain ⟨n, hn⟩ := Int.dvd_of_emod_eq_zero hy.1
      have hu : (u : ℝ) = realForm p.2.1 x - j / (p.1 : ℝ) := hu
      have hn : (p.1 : ℝ) * intForm p.2.1 y - 12 * j = 12 * p.1 * n := by exact_mod_cast hn
      have hp : (p.1 : ℝ) ≠ 0 := by exact_mod_cast hl.1.ne'
      refine ⟨u - n, ?_⟩
      change ((u - n : ℤ) : ℝ) = _
      rw [realForm_sub, realForm_twelfth, Int.cast_sub, hu]
      field_simp
      linarith

/-! ### Every cocycle belongs to a row of the catalogue -/

/-- The matrix $m g_s \operatorname{adj}(m)$, where $g_s$ is `generator k s`. -/
private def imageOf (k : ℕ) (m : IntMat) (s : ℕ) : IntMat :=
  mulMat (mulMat m (generator k s)) (adjMat m)

/-- The check of a row `j` of `rowTable` and a matrix `m` for the `k`-th entry of `pointGroupTable`:
`j < 230`; `m` has determinant $1$; the entry and the point group of the row have the same number of
matrices; the matrices $b_s = m g_s \operatorname{adj}(m)$, for $s = 0, 1, 2$, belong to the point
group of the row; and the invariants `l` have the residues `js` at the vectors
$\operatorname{adj}(m) z_s$, where $z_s$ is the vector of $b_s$ in the row. -/
private def rowOK (k : ℕ) (l : List Invariant) (js : List ℕ) (j : ℕ) (m : IntMat) : Bool :=
  decide (j < 230) && detMat m == 1 && (pointGroup k).length == (rowMatrices j).length &&
    ([0, 1, 2].all fun s ↦ (rowMatrices j).contains (imageOf k m s)) &&
    residuesOK (fun s ↦ mulVec (adjMat m) (rowNumerator j (imageOf k m s))) l js

/-- The check of data `(N, a, l, o)` for the `k`-th entry of `pointGroupTable`: `N` is positive; the
members of `l` pass `invariantOK`; for `s = 0, 1, 2` the generator `generator k s` is the identity
matrix or `splitOK` holds; and `o` has as many members as `residueLists l`, such that each pair of a
list of residues and the member of `o` at the same place, a row and the code of a matrix (for
`balancedMat 3`), passes `rowOK`. -/
private def cocycleOK (k : ℕ) (e : ℕ × FormVec × List Invariant × List (ℕ × ℕ)) : Bool :=
  decide (0 < e.1) && e.2.2.1.all (invariantOK k) &&
    ([0, 1, 2].all fun s ↦ generator k s == oneMat || splitOK k e.1 e.2.1 e.2.2.1 s) &&
    (residueLists e.2.2.1).length == e.2.2.2.length &&
    ((residueLists e.2.2.1).zip e.2.2.2).all fun p ↦
      rowOK k e.2.2.1 p.1 p.2.1 (balancedMat 3 p.2.2)

/-- The statement of `exists_isConjugation` for an entry with data that pass `cocycleOK`. -/
private theorem exists_isConjugation_of_ok {k : ℕ} (hk : k < 73)
    {e : ℕ × FormVec × List Invariant × List (ℕ × ℕ)} (he : cocycleOK k e = true)
    {c : IntMat → ℝ³} (hc : IsCocycle (pointGroup k) c) :
    ∃ j < 230, ∃ m w, detMat m = 1 ∧ IsConjugation (pointGroup k) c j m w := by
  obtain ⟨N, a, l, o⟩ := e
  simp only [cocycleOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨hN, hl⟩, hs⟩, hlen⟩, ho⟩ := he
  have hl := List.all_eq_true.mp hl
  have hpos (p) (hp : p ∈ l) : 0 < p.1 := by
    have h := hl p hp
    simp only [invariantOK, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1
  obtain ⟨js, hjs, hx⟩ := exists_hasResidues l fun p hp ↦ ⟨hpos p hp, mul_eval_mem hk hc (hl p hp)⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hjs
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  have hi' : o[i]? = some (o[i]'(hlen ▸ hlt)) := List.getElem?_eq_getElem _
  have hmem : (js, o[i]'(hlen ▸ hlt)) ∈ (residueLists l).zip o :=
    List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨hi, hi'⟩⟩
  have h := List.all_eq_true.mp ho _ hmem
  dsimp only at h
  generalize balancedMat 3 _ = m at h
  generalize (o[i]'(hlen ▸ hlt)).1 = j at h
  simp only [rowOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hj, hm⟩, hcard⟩, him⟩, hres⟩ := h
  let v : ℝ³ := (N : ℝ)⁻¹ • a.eval
    ((fun s ↦ c (generator k s)) - fun s ↦
      twelfth (mulVec (adjMat m) (rowNumerator j (imageOf k m s))))
  have hv := eval_sub_mem l js hpos hx hres
  refine ⟨j, hj, m, -toLin m v, hm, .of_generators hk hj hc hcard fun s hs3 ↦ ?_⟩
  have hs3' : s ∈ [0, 1, 2] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hb := List.contains_iff_mem.mp (List.all_eq_true.mp him s hs3')
  have hs' := List.all_eq_true.mp hs s hs3'
  rw [Bool.or_eq_true, beq_iff_eq] at hs'
  refine ⟨imageOf k m s, hb, ?_, ?_⟩
  · rw [imageOf, mulMat_assoc, adjMat_mulMat hm, mulMat_oneMat]
  rcases hs' with hg | hs'
  · have h1 := toLin_mem_intLattice m (hc.apply_oneMat (oneMat_mem_pointGroup hk))
    have h2 := (isCocycle_rowCocycle hj).apply_oneMat (oneMat_mem_pointGroup (groupIndex_lt hj))
    rw [imageOf, hg, mulMat_oneMat, mulMat_adjMat hm, toLin_oneMat]
    convert sub_mem h1 h2 using 1
    abel
  · have h1 := toLin_mem_intLattice m (sub_mem_of_splitOK hN hs3 hs' _ hv)
    have h2 : toLin (imageOf k m s) (toLin m v) = toLin m (toLin (generator k s) v) := by
      rw [← toLin_mulMat, imageOf, mulMat_assoc, adjMat_mulMat hm, mulMat_oneMat, toLin_mulMat]
    have h3 : toLin m (twelfth (mulVec (adjMat m) (rowNumerator j (imageOf k m s)))) =
        rowCocycle j (imageOf k m s) := by
      rw [toLin_twelfth, mulVec_mulVec, mulMat_adjMat hm]
      rw [← toLin_twelfth, toLin_oneMat]
      rfl
    convert h1 using 1
    simp only [Pi.sub_apply, map_sub, map_neg, h2, h3]
    change _ = _ - _ - (toLin m v - toLin m (toLin (generator k s) v))
    abel

/-- For each entry of `pointGroupTable`, coded data `(N, a, l, o)` for the check `cocycleOK` (see
`cocycles_ok`): the number `N`; the codes of the three matrices of `a`; the invariants of `l`, each
given by `d`, the code of `f`, the code of the matrix with columns $u_0, u_1, u_2$, and a list of
words with codes of vectors; and the list `o` of rows with codes of matrices. The codes are read by
`cocycleData` and, in the last list, by `balancedMat 3`. -/
private def cocycleTable :
    List (ℕ × (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ × List (List ℕ × ℕ)) × List (ℕ × ℕ)) :=
  [(3, (73, 19, 0), [(3, 81, 81, [([0, 0, 0], 169)])], [(16, 6643), (0, 6643), (219, 6643)]),
    (2, (10, 17, 0), [(4, 81, 81, [([0, 0, 0, 0], 169)])], [(26, 6643), (220, 6643), (27, 6643),
     (1, 6643)]),
    (6, (47385, 27702, 243), [(1, 9, 9, [([0, 0], 12)]), (1, 5833, 1, [([0, 0], 1), ([0, 1, 0, 1],
     1)]), (3, 59049, 59049, [([1, 1, 1], 169)])], [(31, 6643), (2, 6643), (221, 6643)]),
    (2, (45927, 45945, 59049), [(1, 13851, 729, [([1, 1], 13)]), (1, 19756, 1, [([1, 1], 26), ([0,
     1, 0, 1], 1)]), (3, 81, 81, [([0, 0, 0], 169)])], [(32, 6643), (3, 6643), (222, 6643)]),
    (1, (72, 10, 0), [(6, 81, 81, [([0, 0, 0, 0, 0, 0], 169)])], [(33, 6643), (4, 6643), (5, 6643),
     (34, 6643), (224, 6643), (223, 6643)]),
    (2, (1, 9, 118170), [(1, 65763, 6561, [([0, 1, 0, 1], 156)]), (2, 81, 52569, [([0, 0], 169)]),
     (4, 729, 729, [([1, 1, 1, 1], 1)])], [(35, 6643), (225, 6643), (36, 6643), (6, 6643), (37,
     6643), (226, 6643), (38, 6643), (7, 6643)]),
    (2, (5105, 2923, 81), [(1, 9, 9, [([0, 0], 12)]), (1, 12394, 6561, [([0, 0], 2), ([0, 1, 0, 1],
     13)]), (6, 59049, 59049, [([1, 1, 1, 1, 1, 1], 169)])], [(41, 6643), (8, 6643), (9, 6643), (42,
     6643), (228, 6643), (227, 6643)]),
    (2, (1, 5104, 1628), [(1, 657, 9, [([0, 0], 13)]), (1, 479690, 6561, [([0, 0], 156), ([0, 1, 0,
     1, 0, 1], 12)]), (4, 59049, 65610, [([1, 1, 1, 1], 169)])], [(48, 6643), (229, 6643), (49,
     6643), (10, 6643)]),
    (1, (0, 0, 0), [], [(11, 6643)]),
    (2, (1, 9, 0), [(2, 81, 81, [([0, 0], 169)])], [(12, 6643), (13, 6643)]),
    (2, (1, 162, 0), [(1, 657, 9, [([0, 0], 13)])], [(14, 6643)]),
    (1, (657, 81, 0), [(1, 154, 1, [([0, 0, 0], 1)])], [(15, 6643)]),
    (2, (729, 9, 59049), [(2, 81, 81, [([0, 0], 169)]), (2, 6561, 6561, [([1, 1], 13)]), (2, 5833,
     1, [([0, 1, 0, 1], 1)])], [(17, 6643), (18, 6643), (18, 13152), (19, 4618), (18, 975), (19,
     6643), (19, 13152), (20, 6643)]),
    (2, (13194, 9, 59049), [(1, 53217, 729, [([1, 1], 1)]), (1, 45937, 1, [([1, 1], 1), ([0, 1, 0,
     1], 1)]), (2, 81, 81, [([0, 0], 169)])], [(21, 6643), (22, 6643)]),
    (2, (729, 6481, 5914), [(1, 90, 9, [([0, 0], 12)]), (1, 478953, 6561, [([1, 1], 13)]), (2,
     59786, 65610, [([0, 0], 12), ([1, 1], 156), ([0, 1, 0, 1], 12)])], [(23, 6643), (24, 6643)]),
    (4, (2107, 3809, 5347), [(1, 9, 9, [([0, 0], 12)]), (1, 479682, 6561, [([1, 1], 1)]), (1,
     60434, 65610, [([0, 1, 0, 1], 12)])], [(25, 6643)]),
    (1, (720, 0, 72), [(2, 100, 1, [([0, 0, 0, 0], 13)])], [(28, 6643), (29, 6643)]),
    (2, (1, 5104, 1628), [(1, 657, 9, [([0, 0], 13)]), (1, 66339, 6561, [([1, 1, 1], 1)]), (1,
     65530, 111537, [([0, 0], 13), ([0, 1, 0, 1], 1)])], [(30, 6643)]),
    (2, (14580, 6570, 45927), [(1, 81, 81, [([0, 0], 156)]), (1, 64882, 59049, [([0, 0], 13), ([0,
     1, 0, 1], 1)]), (2, 51031, 472393, [([0, 0], 26), ([0, 1, 0, 1], 2), ([1, 1, 1, 1], 156)])],
     [(39, 6643), (40, 6643)]),
    (2, (13194, 9, 118170), [(1, 112266, 729, [([1, 1, 1], 1)]), (1, 46585, 1, [([1, 1, 1], 1),
     ([0, 1, 0, 1, 0, 1], 1)]), (2, 81, 82, [([0, 0], 169)])], [(43, 6643), (44, 6643)]),
    (1, (648, 657, 52497), [(1, 66339, 729, [([1, 1], 13)]), (1, 316, 1, [([0, 0, 0], 169)]), (2,
     66177, 64881, [([1, 1], 39), ([0, 0, 0], 2028), ([0, 1, 0, 1, 0, 1], 1)])], [(45, 6643), (46,
     6643)]),
    (4, (2025, 419418, 118908), [(1, 6561, 6561, [([1, 1, 1], 169)]), (1, 657, 9, [([0, 0], 13)]),
     (1, 5914, 1, [([1, 1, 1], 169), ([0, 1, 0, 1, 0, 1], 156)])], [(47, 6643)]),
    (1, (419256, 120204, 59778), [(1, 9, 9, [([0, 0], 12)]), (1, 72091, 6561, [([0, 0], 3), ([0, 1,
     0, 1, 0, 1], 13)]), (2, 118747, 52489, [([0, 0], 6), ([1, 1, 1, 1], 1), ([0, 1, 0, 1, 0, 1],
     26)])], [(50, 6643), (51, 6643)]),
    (2, (413343, 178524, 59859), [(1, 9, 9, [([0, 0, 0], 169)]), (1, 484786, 6561, [([0, 0, 0],
     1859), ([0, 1, 0, 1], 13)]), (2, 5833, 52489, [([0, 0, 0], 1521), ([0, 1, 0, 1], 26), ([1, 1,
     1, 1], 156)])], [(52, 6643), (53, 6643)]),
    (2, (1, 0, 0), [(2, 9, 9, [([0, 0], 13)]), (2, 81, 81, [([0, 0], 169)])], [(54, 6643), (55,
     4618), (55, 6643), (55, 7129)]),
    (1, (9, 0, 0), [(1, 73, 1, [([0, 0], 1)]), (2, 81, 81, [([0, 0], 169)])], [(56, 6643), (57,
     6643)]),
    (2, (1, 9, 81), [], [(58, 6643)]),
    (2, (729, 9, 0), [(2, 81, 81, [([0, 0], 169)]), (2, 6561, 6561, [([1, 1], 13)]), (2, 59049,
     59049, [([1, 1], 169)]), (2, 5833, 1, [([0, 1, 0, 1], 1)])], [(59, 6643), (62, 13152), (61,
     6643), (65, 13152), (62, 6643), (66, 6643), (65, 6643), (68, 6643), (60, 6643), (64, 13152),
     (60, 13152), (63, 13152), (63, 6643), (67, 6643), (64, 6643), (67, 13152)]),
    (2, (13194, 9, 0), [(1, 53217, 729, [([1, 1], 1)]), (1, 45937, 1, [([1, 1], 1), ([0, 1, 0, 1],
     1)]), (2, 59049, 59049, [([1, 1], 169)]), (2, 81, 81, [([0, 0], 169)])], [(69, 6643), (71,
     6618), (70, 6643), (71, 6643)]),
    (2, (729, 162, 0), [(1, 657, 9, [([0, 0], 13)]), (1, 478953, 6561, [([0, 0], 156), ([0, 1, 0,
     1], 13)]), (2, 59049, 65610, [([1, 1], 169)]), (2, 5833, 1, [([0, 1, 0, 1], 1)])], [(72, 6643),
     (73, 6643), (74, 6643), (75, 6643)]),
    (2, (810, 567, 0), [(1, 90, 9, [([0, 0], 12)]), (1, 65610, 6561, [([1, 1], 12)]), (2, 59049,
     111537, [([1, 1], 167)]), (2, 5833, 1, [([1, 1], 11), ([0, 1, 0, 1], 1)])], [(76, 6643), (77,
     13656), (77, 6643), (78, 6643)]),
    (1, (729, 648, 0), [(1, 9, 9, [([0, 0], 12)]), (1, 64881, 59049, [([1, 1], 12)]), (1, 8675,
     6561, [([0, 0], 1), ([1, 1], 1), ([0, 1, 0, 1], 12)]), (2, 5185, 6562, [([0, 0], 11), ([1, 1],
     24), ([0, 1, 0, 1], 2)])], [(79, 6643), (80, 6643)]),
    (2, (1, 9, 81), [(2, 59049, 59049, [([1, 1], 169)]), (2, 737, 729, [([0, 1, 0, 1], 12)]), (2,
     6633, 6561, [([0, 1, 0, 1], 156)])], [(81, 6643), (82, 6643), (82, 13152), (82, 13153), (83,
     6643), (84, 6643), (84, 13152), (84, 13153)]),
    (2, (729, 118746, 81), [(1, 478953, 6561, [([1, 1], 13)]), (1, 413433, 9, [([1, 1], 13), ([0,
     1, 0, 1], 13)]), (2, 5833, 1, [([0, 1, 0, 1], 1)])], [(85, 6643), (86, 6643)]),
    (2, (10, 17, 81), [], [(87, 6643)]), (4, (2, 593, 181), [], [(88, 6643)]),
    (1, (729, 5841, 0), [(1, 73, 1, [([0, 0], 1)]), (1, 484785, 6561, [([1, 1, 1], 12)]), (1,
     59931, 65610, [([0, 1, 0, 1], 156)]), (2, 81, 524961, [([0, 0], 169)])], [(89, 6643), (90,
     6643)]),
    (3, (53217, 13851, 0), [(1, 9, 9, [([0, 0], 12)]), (1, 5833, 1, [([0, 0], 1), ([0, 1, 0, 1],
     1)]), (2, 81, 81, [([0, 0], 169)]), (1, 59049, 59049, [([0, 0], 169), ([1, 1, 1], 169), ([0, 1,
     0, 1], 2028)])], [(91, 6643), (92, 6643)]),
    (1, (52488, 52497, 0), [(1, 13851, 729, [([1, 1], 13)]), (1, 19756, 1, [([1, 1], 26), ([0, 1,
     0, 1], 1)]), (2, 59049, 59049, [([1, 1], 169)]), (1, 81, 81, [([0, 0, 0], 169), ([1, 1], 169),
     ([0, 1, 0, 1], 2028)])], [(93, 6643), (94, 6643)]),
    (2, (658, 98, 154), [], [(95, 6643)]), (2, (63, 20, 81), [], [(96, 6643)]),
    (6, (65, 38, 243), [], [(97, 6643)]),
    (2, (531441, 9, 43046721), [(2, 59049, 59049, [([1, 1], 169)]), (2, 4782969, 4782969, [([2, 2],
     13)]), (2, 737, 729, [([0, 1, 0, 1], 12)]), (2, 6633, 6561, [([0, 1, 0, 1], 156)]), (2,
     4251529, 730, [([0, 2, 0, 2], 1)]), (2, 344373849, 81, [([0, 2, 0, 2], 169)])], [(98, 6643),
     (99, 4618), (100, 4618), (101, 4618), (99, 6643), (110, 6643), (107, 1548), (111, 4618), (100,
     6643), (107, 2223), (99, 13152), (110, 13152), (101, 6643), (111, 6643), (110, 975), (113,
     6643), (100, 2223), (101, 2223), (104, 4618), (105, 4618), (100, 13152), (107, 4618), (102,
     13152), (108, 4618), (102, 6643), (108, 2223), (107, 975), (111, 2223), (103, 6643), (112,
     6643), (101, 13152), (111, 13152), (100, 1548), (100, 975), (102, 4618), (103, 975), (101,
     1548), (107, 6643), (108, 1548), (112, 975), (104, 6643), (102, 975), (107, 13152), (101, 975),
     (105, 6643), (108, 6643), (111, 1548), (111, 975), (103, 1548), (102, 2223), (106, 4618), (106,
     2223), (102, 1548), (104, 13152), (109, 13152), (106, 13152), (106, 6643), (109, 6643), (112,
     1548), (108, 975), (106, 1548), (106, 975), (108, 13152), (105, 13152)]),
    (2, (1, 9565946, 43046721), [(1, 38795193, 531441, [([2, 2], 1)]), (1, 33480793, 9, [([2, 2],
     1), ([0, 2, 0, 2], 1)]), (1, 33488073, 729, [([2, 2], 1), ([1, 2, 1, 2], 1)]), (2, 59049,
     59049, [([1, 1], 169)]), (2, 344373849, 81, [([0, 2, 0, 2], 169)]), (2, 33487345, 12393, [([2,
     2], 2), ([0, 1, 0, 1], 156), ([0, 2, 0, 2], 2)])], [(114, 6643), (115, 6643), (118, 6643),
     (119, 6643), (116, 6643), (117, 6643), (116, 6618), (117, 6618)]),
    (2, (531441, 43047288, 43046721), [(1, 90, 9, [([0, 0], 12)]), (1, 65610, 6561, [([1, 1],
     12)]), (1, 349156899, 4782969, [([0, 0], 12), ([0, 2, 0, 2], 156)]), (2, 59049, 111537, [([1,
     1], 169)]), (2, 5833, 1, [([1, 1], 11), ([0, 1, 0, 1], 1)]), (2, 348626106, 730, [([1, 1], 2),
     ([0, 1, 0, 1], 12), ([0, 2, 0, 2], 157)])], [(120, 6643), (122, 13309), (121, 6643), (122,
     13656), (122, 6643), (121, 13656), (123, 6643), (121, 13309)]),
    (2, (86565834, 215351705, 59049), [(1, 9, 9, [([0, 0], 12)]), (1, 344905209, 531441, [([2, 2],
     1)]), (1, 8026, 6561, [([0, 0], 12), ([0, 1, 0, 1], 12)]), (1, 301386825, 46656, [([2, 2], 1),
     ([1, 2, 1, 2], 1)]), (1, 339590881, 81, [([0, 0], 12), ([2, 2], 1), ([0, 2, 0, 2], 1)]), (2,
     4782969, 4783050, [([0, 0], 2), ([0, 1, 0, 1], 170), ([0, 2, 0, 2], 11), ([1, 2, 1, 2], 2)])],
     [(124, 6643), (125, 6643)]),
    (2, (729, 9, 118170), [(1, 65763, 6561, [([0, 1, 0, 1], 156)]), (2, 81, 52569, [([0, 0],
     169)]), (2, 5833, 1, [([0, 1, 0, 1], 1)])], [(126, 6643), (127, 6643), (128, 6643), (129,
     6643)]),
    (2, (1, 13130, 59049), [(1, 7307, 729, [([0, 1, 0, 1], 12)]), (2, 81, 81, [([0, 0], 169)]), (2,
     9, 5841, [([0, 0], 13)])], [(130, 6643), (131, 6643), (132, 6643), (133, 6643)]),
    (4, (2, 5122, 2923), [(1, 81, 81, [([0, 0], 156)]), (1, 64882, 59049, [([0, 0], 13), ([0, 1, 0,
     1], 1)]), (2, 7370, 6561, [([0, 0], 143), ([0, 1, 0, 1], 167)])], [(134, 6643), (135, 6643)]),
    (2, (567, 9, 118674), [(1, 163, 1, [([0, 0], 169)]), (1, 485505, 6561, [([0, 1, 0, 1], 156)]),
     (2, 891, 7290, [([0, 0], 338), ([0, 1, 0, 1], 12)])], [(136, 6643), (137, 6643)]),
    (2, (1, 13130, 0), [(1, 7307, 729, [([0, 1, 0, 1], 12)]), (2, 81, 81, [([0, 0], 169)]), (2, 9,
     5841, [([0, 0], 13)]), (2, 59049, 59049, [([0, 0], 2028), ([0, 1, 0, 1], 169)])], [(138, 6643),
     (143, 6643), (140, 6643), (145, 6643), (139, 6643), (142, 6643), (141, 6643), (144, 6643)]),
    (1, (72, 0, 52488), [(1, 19, 1, [([0, 0], 13)]), (1, 65025, 59049, [([0, 0], 156), ([0, 1, 0,
     1], 1)]), (2, 81, 472473, [([0, 0], 169)]), (2, 7299, 59778, [([0, 1, 0, 1], 13)])], [(146,
     6643), (147, 6643), (148, 6643), (149, 6643)]),
    (2, (1467, 9, 81), [(1, 5176, 1, [([0, 1, 0, 1, 1, 1], 1)]), (2, 59697, 59049, [([0, 1, 0, 1,
     1, 1], 2028)]), (2, 12465, 6561, [([0, 1, 0, 1, 1, 1], 157)])], [(150, 6643), (152, 6643),
     (151, 6643), (153, 6643)]),
    (2, (459432, 13770, 81), [(1, 46017, 9, [([0, 1, 0, 1, 1, 1], 13)]), (1, 131788, 1, [([0, 1, 0,
     1, 1, 1], 2184)]), (2, 132516, 729, [([0, 1, 0, 1, 1, 1], 2014)])], [(154, 6643), (155,
     6643)]),
    (2, (1, 5266, 1466), [(1, 657, 9, [([0, 0], 13)]), (1, 7946, 6561, [([0, 1, 0, 1], 12)]), (2,
     59697, 59049, [([0, 0], 26), ([0, 1, 0, 1], 156)])], [(156, 6643), (157, 6643)]),
    (2, (5105, 2923, 81), [(1, 9, 9, [([0, 0], 12)]), (1, 12394, 6561, [([0, 0], 2), ([0, 1, 0, 1],
     13)]), (2, 59697, 59049, [([0, 1, 0, 1], 2028)])], [(158, 6643), (159, 6643)]),
    (2, (5105, 2923, 59049), [(1, 9, 9, [([0, 0], 12)]), (1, 12394, 6561, [([0, 0], 2), ([0, 1, 0,
     1], 13)]), (2, 81, 81, [([0, 0], 169)])], [(160, 6643), (161, 6643)]),
    (6, (47385, 27702, 243), [(1, 9, 9, [([0, 0], 12)]), (1, 5833, 1, [([0, 0], 1), ([0, 1, 0, 1],
     1)]), (2, 59697, 59049, [([0, 1, 0, 1], 2028)])], [(162, 6643), (163, 6643)]),
    (2, (45927, 45945, 81), [(1, 13851, 729, [([1, 1], 13)]), (1, 19756, 1, [([1, 1], 26), ([0, 1,
     0, 1], 1)]), (2, 59697, 59049, [([0, 1, 0, 1], 2028)])], [(164, 6643), (165, 6643)]),
    (1, (5833, 1466, 0), [(1, 9, 9, [([0, 0], 12)]), (1, 12394, 6561, [([0, 0], 2), ([0, 1, 0, 1],
     13)]), (2, 81, 81, [([0, 0], 169)]), (2, 59049, 59049, [([0, 0], 2028), ([0, 1, 0, 1], 169)])],
     [(166, 6643), (168, 6643), (169, 6643), (167, 6643)]),
    (2, (47392, 31351, 81), [(1, 5114, 9, [([0, 1, 0, 1, 1, 1, 1, 1], 1)]), (2, 59697, 59049, [([0,
     1, 0, 1, 1, 1, 1, 1], 2028)]), (1, 18228, 52552, [([0, 1, 0, 1, 1, 1, 1, 1], 157)])], [(170,
     6643), (171, 6643)]),
    (2, (531441, 47829690, 81310473), [(1, 301327137, 9, [([0, 2, 2, 2, 0, 2], 13)]), (1,
     383116473, 6561, [([1, 2, 1, 2], 13)]), (2, 59049, 65610, [([1, 2, 1, 2], 156), ([0, 1, 2, 0,
     1, 2], 156), ([0, 2, 2, 2, 0, 2], 13)]), (2, 4252257, 729, [([1, 2, 1, 2], 1)]), (2, 4251529,
     1, [([0, 1, 0, 1], 1), ([1, 2, 1, 2], 1)]), (2, 349156818, 153, [([0, 1, 0, 1], 156), ([1, 2,
     1, 2], 156), ([0, 1, 2, 0, 1, 2], 13), ([0, 2, 2, 2, 0, 2], 13)])], [(172, 6643), (174, 6643),
     (181, 6643), (183, 6643), (180, 6643), (182, 6643), (173, 6643), (175, 6643), (176, 6643),
     (178, 6643), (185, 6643), (187, 6643), (184, 6643), (186, 6643), (177, 6643), (179, 6643)]),
    (2, (9611865, 6561, 95705307), [(1, 81, 81, [([0, 0], 156)]), (1, 72234, 59049, [([0, 0], 156),
     ([0, 1, 0, 1], 156)]), (1, 47298250, 1, [([0, 0], 13), ([0, 2, 0, 2], 1)]), (1, 3766761, 729,
     [([0, 0], 39), ([0, 1, 0, 1], 13), ([0, 2, 0, 2], 1), ([0, 1, 2, 0, 1, 2], 12)]), (2,
     382637529, 123210, [([0, 2, 0, 2], 13)]), (2, 378399114, 532900, [([0, 0], 117), ([0, 1, 0, 1],
     155), ([0, 2, 0, 2], 26), ([0, 1, 2, 0, 1, 2], 2)])], [(188, 6643), (189, 6643), (190, 6643),
     (191, 6643)]),
    (2, (13842, 90, 153), [(1, 53217, 729, [([1, 1], 1)]), (1, 105067, 59049, [([1, 1], 1), ([0, 1,
     0, 1, 0, 1], 1)]), (2, 46018, 472393, [([1, 1], 2), ([1, 1], 2028), ([0, 1, 0, 1, 0, 1], 2)])],
     [(192, 6643), (193, 6643)]),
    (1, (648, 657, 59697), [(1, 316, 1, [([0, 0, 0], 169)]), (1, 66330, 6561, [([0, 0, 0], 2028),
     ([0, 0, 1, 0, 0, 1], 1)]), (2, 1044, 729, [([0, 0, 0], 338), ([0, 0, 1, 0, 0, 1], 168)])],
     [(194, 6643), (195, 6643)]),
    (4, (1458, 417719, 123932), [(1, 90, 9, [([0, 0], 12)]), (1, 7946, 6561, [([0, 1, 0, 1, 0, 1],
     13)]), (2, 81, 6714, [([0, 0], 169)])], [(196, 6643), (197, 6643)]),
    (2, (13288941, 22854879, 43046721), [(1, 9, 9, [([0, 0], 12)]), (1, 4251529, 1, [([0, 0], 1),
     ([0, 2, 0, 2], 1)]), (1, 3728106, 6561, [([0, 0], 1), ([0, 1, 0, 1], 12), ([0, 2, 0, 2], 2)]),
     (2, 472473, 81, [([0, 1, 0, 1], 169)]), (2, 344432817, 59130, [([0, 1, 0, 1], 2028), ([0, 2, 0,
     2], 169)]), (1, 34548039, 1076735, [([0, 1, 0, 1], 2), ([0, 2, 0, 2], 10), ([0, 1, 2, 0, 1, 2],
     12)])], [(198, 6643), (200, 6643), (199, 6643), (201, 6643)]),
    (2, (13194, 9, 47394), [(1, 46018, 1, [([0, 1, 0, 1, 0, 1, 1, 1, 1], 13)]), (2, 81, 89, [([0,
     0], 169)]), (2, 71514, 59049, [([0, 0], 169), ([0, 1, 1, 1, 0, 1, 1, 1], 1), ([0, 1, 0, 1, 0,
     1, 1, 1, 1], 143)])], [(202, 6643), (204, 6643), (203, 6643), (203, 13152)]),
    (1, (53145, 657, 9), [(1, 230364, 729, [([1, 1, 1], 169)]), (1, 118252, 1, [([0, 1, 1, 0, 1,
     1], 156)]), (2, 112194, 63430, [([1, 1, 1], 169), ([0, 0, 1, 0, 0, 1], 12)])], [(205, 6643),
     (206, 6643)]),
    (2, (413343, 6642, 52569), [(1, 657, 9, [([0, 0], 13)]), (1, 119475, 729, [([0, 1, 0, 1, 0, 1,
     1, 1, 1], 2028)]), (2, 118099, 1, [([0, 1, 1, 1, 0, 1, 1, 1], 1)])], [(207, 6643), (208,
     6643)]),
    (2, (13842, 90, 153), [(1, 7946, 729, [([0, 1, 0, 1], 12)]), (2, 59697, 59049, [([0, 1, 0, 1],
     12), ([0, 0, 0, 1, 1, 0, 0, 0, 1, 1], 1)]), (2, 46018, 730, [([0, 1, 0, 1], 2), ([0, 0, 0, 1,
     1, 0, 0, 0, 1, 1], 2028)])], [(209, 6643), (210, 6643), (211, 6643), (212, 6643)]),
    (1, (53136, 657, 9), [(1, 737, 729, [([0, 1, 1, 1, 0, 1, 1, 1], 13)]), (1, 118234, 730, [([0,
     0, 1, 0, 0, 1], 1), ([0, 1, 1, 1, 0, 1, 1, 1], 156)]), (2, 112257, 64159, [([0, 0, 1, 0, 0, 1],
     2028)])], [(213, 6643), (214, 6643)]),
    (2, (413343, 125388, 171315), [(1, 90, 9, [([0, 0], 12)]), (2, 81, 153, [([0, 0], 167)]), (2,
     5833, 1, [([0, 0], 2), ([0, 1, 0, 1, 0, 1, 0, 1], 13)])], [(215, 6643), (216, 6643), (217,
     6643), (218, 6643)])]

/-- The decoded entry of `cocycleTable`: codes of matrices are read by `balancedMat 9`, and codes of
vectors by `balancedVec 13`. The codes of matrices in the last list are kept. -/
private def cocycleData (k : ℕ) : ℕ × FormVec × List Invariant × List (ℕ × ℕ) :=
  let e := cocycleTable[k]?.getD (0, (0, 0, 0), [], [])
  (e.1, (balancedMat 9 e.2.1.1, balancedMat 9 e.2.1.2.1, balancedMat 9 e.2.1.2.2),
    e.2.2.1.map fun p ↦ (p.1, balancedMat 9 p.2.1, balancedMat 9 p.2.2.1,
      p.2.2.2.map fun q ↦ (q.1, balancedVec 13 q.2)), e.2.2.2)

/-- For `n < 4`, the entries `k < 73` with `k % 4 = n` pass `cocycleOK` with their data of
`cocycleTable`. -/
private theorem cocycles_ok (n : ℕ) (hn : n < 4) : (List.range 73).all (fun k ↦ k % 4 != n ||
    cocycleOK k (cocycleData k)) = true := by
  interval_cases n <;> decide +kernel

/-- **Cocycles on the point groups.** Let $c$ be a cocycle modulo $\mathbb{Z}^3$ on the matrices of
an entry `k < 73` of `pointGroupTable`: $a\, c(b) + c(a) - c(a b) \in \mathbb{Z}^3$ for all $a$, $b$
in the entry. Then there are a row `j < 230` of `rowTable`, an integer matrix $m$ of determinant $1$
and $w \in \mathbb{R}^3$ such that $x \mapsto m x + w$ carries the maps $x \mapsto a x + c(a)$ to
the maps of the row up to integer translations, in the sense of `IsConjugation`. -/
theorem exists_isConjugation {k : ℕ} (hk : k < 73) {c : IntMat → ℝ³}
    (hc : IsCocycle (pointGroup k) c) :
    ∃ j < 230, ∃ m w, detMat m = 1 ∧ IsConjugation (pointGroup k) c j m w := by
  refine exists_isConjugation_of_ok hk (e := cocycleData k) ?_ hc
  simpa using List.all_eq_true.mp (cocycles_ok (k % 4) (Nat.mod_lt k (by simp))) k
    (List.mem_range.mpr hk)

end MathlibExt.Geometry.SpaceGroups
