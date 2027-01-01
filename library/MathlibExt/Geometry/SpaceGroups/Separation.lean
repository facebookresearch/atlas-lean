/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpaceGroups.LatticeAction

/-!
# The rows of the catalogue are pairwise inequivalent

`eq_of_isConjugation`: if an affine map whose linear part is an integer matrix of determinant `1`
carries row `i` of `rowTable` to row `j`, then `i = j`.
-/

@[expose] public section

namespace MathlibExt.Geometry.SpaceGroups

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Conjugate matrices -/

/-- The trace of an integer matrix. -/
private def traceMat (m : IntMat) : ℤ := m.1.1 + m.2.1.2.1 + m.2.2.2.2

/-- $\operatorname{tr}(a b) = \operatorname{tr}(b a)$ for integer matrices. -/
private theorem traceMat_mulMat_comm (a b : IntMat) :
    traceMat (mulMat a b) = traceMat (mulMat b a) := by
  simp only [traceMat, mulMat, mulVec]
  ring

/-- If $\det(m) = 1$ and $m a = b m$, then $b = m a \operatorname{adj}(m)$. -/
private theorem eq_of_mulMat_eq {m a b : IntMat} (hm : detMat m = 1)
    (h : mulMat m a = mulMat b m) : b = mulMat (mulMat m a) (adjMat m) := by
  rw [h, mulMat_assoc, mulMat_adjMat hm, mulMat_oneMat]

/-- The integer matrix $a$ is congruent to the identity matrix modulo $2$. -/
private def isOneModTwo (a : IntMat) : Bool :=
  a.1.1 % 2 == 1 && a.1.2.1 % 2 == 0 && a.1.2.2 % 2 == 0 &&
    (a.2.1.1 % 2 == 0 && a.2.1.2.1 % 2 == 1 && a.2.1.2.2 % 2 == 0) &&
    (a.2.2.1 % 2 == 0 && a.2.2.2.1 % 2 == 0 && a.2.2.2.2 % 2 == 1)

/-- `isOneModTwo a` holds if and only if $a = 1 + 2 u$ for some integer matrix $u$. -/
private theorem isOneModTwo_iff (a : IntMat) :
    isOneModTwo a = true ↔ ∃ u : IntMat, a = oneMat + (2 : ℤ) • u := by
  simp only [isOneModTwo, Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h
    refine ⟨((a.1.1 / 2, a.1.2.1 / 2, a.1.2.2 / 2), (a.2.1.1 / 2, a.2.1.2.1 / 2, a.2.1.2.2 / 2),
      (a.2.2.1 / 2, a.2.2.2.1 / 2, a.2.2.2.2 / 2)), ?_⟩
    ext <;> simp [oneMat] <;> omega
  · rintro ⟨u, rfl⟩
    simp [oneMat]

/-- If $\det(m) = 1$, $m a = b m$ and $a$ is congruent to the identity matrix modulo $2$, so is $b$.
-/
private theorem isOneModTwo_of_conj {m a b : IntMat} (hm : detMat m = 1)
    (h : mulMat m a = mulMat b m) (ha : isOneModTwo a = true) : isOneModTwo b = true := by
  rw [isOneModTwo_iff] at ha ⊢
  obtain ⟨u, rfl⟩ := ha
  refine ⟨mulMat (mulMat m u) (adjMat m), ?_⟩
  have h1 : mulMat m (oneMat + (2 : ℤ) • u) = m + (2 : ℤ) • mulMat m u := by
    ext <;> simp [mulMat, mulVec, oneMat] <;> ring
  have h2 (v : IntMat) : mulMat (m + (2 : ℤ) • v) (adjMat m) =
      mulMat m (adjMat m) + (2 : ℤ) • mulMat v (adjMat m) := by
    ext <;> simp [mulMat, mulVec] <;> ring
  rw [eq_of_mulMat_eq hm h, h1, h2, mulMat_adjMat hm]

/-- If $\det(m) = 1$, then $\det(\operatorname{adj}(m)) = 1$. -/
private theorem detMat_adjMat {m : IntMat} (hm : detMat m = 1) : detMat (adjMat m) = 1 := by
  have := congrArg detMat (mulMat_adjMat hm)
  rwa [detMat_mulMat, hm, one_mul] at this

/-- The trace of an integer matrix, its determinant, and whether it is congruent to the identity
matrix modulo $2$. -/
private def kind (a : IntMat) : ℤ × ℤ × Bool := (traceMat a, detMat a, isOneModTwo a)

/-- If $\det(m) = 1$ and $m a = b m$, then $a$ and $b$ have the same `kind`. -/
private theorem kind_eq_of_conj {m a b : IntMat} (hm : detMat m = 1)
    (h : mulMat m a = mulMat b m) : kind a = kind b := by
  have h1 : traceMat a = traceMat b := by
    rw [eq_of_mulMat_eq hm h, mulMat_assoc, traceMat_mulMat_comm, mulMat_assoc, adjMat_mulMat hm,
      mulMat_oneMat]
  have h2 : detMat a = detMat b := by
    have := congrArg detMat h
    rwa [detMat_mulMat, detMat_mulMat, hm, one_mul, mul_one] at this
  have hm' := detMat_adjMat hm
  have h' : mulMat (adjMat m) b = mulMat a (adjMat m) := by
    rw [eq_of_mulMat_eq hm h, ← mulMat_assoc, ← mulMat_assoc, adjMat_mulMat hm, oneMat_mulMat]
  rw [kind, kind, h1, h2]
  congr 2
  exact Bool.eq_iff_iff.mpr ⟨isOneModTwo_of_conj hm h, isOneModTwo_of_conj hm' h'⟩

/-! ### Conjugations between rows -/

section Conjugation

variable {i j : ℕ} {m : IntMat} {w : ℝ³}

/-- Let $\det(m) = 1$, and let $x \mapsto m x + w$ carry row `i` to row `j` in the sense of
`IsConjugation`. Then for each matrix $b$ of the point group of row `j` there is a matrix $a$ of the
point group of row `i` with $m a = b m$. -/
private theorem exists_mulMat_eq (hi : i < 230) (hm : detMat m = 1)
    (h : IsConjugation (rowMatrices i) (rowCocycle i) j m w) {b : IntMat} (hb : b ∈ rowMatrices j) :
    ∃ a ∈ rowMatrices i, mulMat m a = mulMat b m := by
  refine exists_mem_of_length_le (R := fun a b ↦ mulMat m a = mulMat b m)
    (nodup_pointGroup (groupIndex_lt hi)) h.length_eq.symm.le (fun a ha ↦ ?_)
    (fun a _ a' _ b h h' ↦ mulMat_left_cancel hm (h.trans h'.symm)) b hb
  obtain ⟨b, hb, he, -⟩ := h.exists_mem a ha
  exact ⟨b, hb, he⟩

/-- Let $\det(m) = 1$. If $x \mapsto m x + w$ carries row `i` to row `j` in the sense of
`IsConjugation`, then $x \mapsto \operatorname{adj}(m) x - \operatorname{adj}(m) w$ carries row `j`
to row `i`. -/
private theorem IsConjugation.symm (hi : i < 230) (hm : detMat m = 1)
    (h : IsConjugation (rowMatrices i) (rowCocycle i) j m w) :
    IsConjugation (rowMatrices j) (rowCocycle j) i (adjMat m) (-toLin (adjMat m) w) := by
  refine ⟨h.length_eq.symm, fun b hb ↦ ?_⟩
  obtain ⟨a, ha, he⟩ := exists_mulMat_eq hi hm h hb
  obtain ⟨b', hb', he', hd⟩ := h.exists_mem a ha
  obtain rfl : b = b' := mulMat_right_cancel hm (he.symm.trans he')
  have h1 : mulMat (adjMat m) b = mulMat a (adjMat m) := by
    rw [eq_of_mulMat_eq hm he, ← mulMat_assoc, ← mulMat_assoc, adjMat_mulMat hm, oneMat_mulMat]
  refine ⟨a, ha, h1, ?_⟩
  have h2 := neg_mem (toLin_mem_intLattice (adjMat m) hd)
  convert h2 using 1
  simp only [map_sub, map_add, map_neg, ← toLin_mulMat, adjMat_mulMat hm, h1, toLin_oneMat]
  abel

/-- Let $a$ be a matrix of determinant $1$ in the point group of row `i`, with translation part
$c(a)$. If $x \mapsto m x + w$ carries row `i` to row `j` in the sense of `IsConjugation`, so does
$x \mapsto m a x + m\, c(a) + w$. -/
private theorem IsConjugation.comp_inner (hi : i < 230)
    (h : IsConjugation (rowMatrices i) (rowCocycle i) j m w) {a : IntMat} (ha : a ∈ rowMatrices i)
    (hdet : detMat a = 1) :
    IsConjugation (rowMatrices i) (rowCocycle i) j (mulMat m a) (toLin m (rowCocycle i a) + w) := by
  have hk := groupIndex_lt hi
  refine ⟨h.length_eq, fun b hb ↦ ?_⟩
  obtain ⟨e, he, hea⟩ := exists_mem_of_length_le (R := fun e c ↦ mulMat e a = c)
    (nodup_pointGroup hk) le_rfl (fun e he ↦ ⟨_, mulMat_mem_pointGroup hk he ha, rfl⟩)
    (fun e _ e' _ c h h' ↦ mulMat_right_cancel hdet (h.trans h'.symm)) _
    (mulMat_mem_pointGroup hk ha hb)
  obtain ⟨b', hb', hm, hd⟩ := h.exists_mem e he
  refine ⟨b', hb', ?_, ?_⟩
  · rw [mulMat_assoc, ← hea, ← mulMat_assoc, hm, mulMat_assoc]
  · have h1 := isCocycle_rowCocycle hi a ha b hb
    have h2 := isCocycle_rowCocycle hi e he a ha
    rw [hea] at h2
    have h3 := add_mem hd (toLin_mem_intLattice m (sub_mem h1 h2))
    convert h3 using 1
    simp only [map_sub, map_add, toLin_mulMat, ← toLin_mulMat b' m, ← hm]
    abel

end Conjugation

/-! ### The number of matrices of each kind -/

/-- The number $64^e$ with $e = 4 \max(t + 3, 0) + 2 \max(d, 0) + p$, where $t$ is the trace of $a$,
$d$ its determinant, and $p$ is $1$ if $a$ is congruent to the identity matrix modulo $2$ and $0$
otherwise. -/
private def weight (a : IntMat) : ℕ :=
  64 ^ (4 * (traceMat a + 3).toNat + 2 * (detMat a).toNat + if isOneModTwo a then 1 else 0)

/-- The sum of the numbers `weight a` over the matrices of the `k`-th entry of `pointGroupTable`. -/
private def signature (k : ℕ) : ℕ := ((pointGroup k).map weight).sum

/-- Let $\det(m) = 1$. If $x \mapsto m x + w$ carries row `i` to row `j` in the sense of
`IsConjugation`, the point groups of the two rows have the same `signature`. -/
private theorem signature_eq {i j : ℕ} {m : IntMat} {w : ℝ³} (hi : i < 230) (hm : detMat m = 1)
    (h : IsConjugation (rowMatrices i) (rowCocycle i) j m w) :
    signature (groupIndex j) = signature (groupIndex i) := by
  choose! f hf using h.exists_mem
  have hnd : ((rowMatrices i).map f).Nodup := by
    refine (nodup_pointGroup (groupIndex_lt hi)).map_on fun a ha b hb he ↦ ?_
    apply mulMat_left_cancel hm
    rw [(hf a ha).2.1, (hf b hb).2.1, he]
  have hsub : (rowMatrices i).map f ⊆ rowMatrices j := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact (hf a ha).1
  have hperm := (hnd.subperm hsub).perm_of_length_le (by rw [List.length_map, h.length_eq])
  change ((rowMatrices j).map weight).sum = ((rowMatrices i).map weight).sum
  rw [← (hperm.map weight).sum_eq, List.map_map]
  congr 1
  refine List.map_congr_left fun a ha ↦ ?_
  have := kind_eq_of_conj hm (hf a ha).2.1
  simp only [kind, Prod.mk.injEq] at this
  simp only [Function.comp_apply, weight, this]

/-! ### Integral solutions of the conjugation equations -/

/-- For `n < 9`, the entry of an integer matrix at place `n`, column after column. -/
private def entry (m : IntMat) (n : ℕ) : ℤ := triple (triple m (n / 3)) (n % 3)

/-- `entry` is additive in the matrix. -/
private theorem entry_add (a b : IntMat) (n : ℕ) : entry (a + b) n = entry a n + entry b n := by
  unfold entry triple
  split_ifs <;> rfl

/-- `entry` commutes with integer multiples of the matrix. -/
private theorem entry_smul (z : ℤ) (a : IntMat) (n : ℕ) : entry (z • a) n = z * entry a n := by
  unfold entry triple
  split_ifs <;> rfl

/-- $a (b + c) = a b + a c$ for integer matrices. -/
private theorem mulMat_add (a b c : IntMat) : mulMat a (b + c) = mulMat a b + mulMat a c := by
  ext <;> simp [mulMat, mulVec] <;> ring

/-- $(a + b) c = a c + b c$ for integer matrices. -/
private theorem add_mulMat (a b c : IntMat) : mulMat (a + b) c = mulMat a c + mulMat b c := by
  ext <;> simp [mulMat, mulVec] <;> ring

/-- $a (z b) = z (a b)$ for integer matrices $a$, $b$ and an integer $z$. -/
private theorem mulMat_smul (z : ℤ) (a b : IntMat) : mulMat a (z • b) = z • mulMat a b := by
  ext <;> simp [mulMat, mulVec] <;> ring

/-- $(z a) b = z (a b)$ for integer matrices $a$, $b$ and an integer $z$. -/
private theorem smul_mulMat (z : ℤ) (a b : IntMat) : mulMat (z • a) b = z • mulMat a b := by
  ext <;> simp [mulMat, mulVec] <;> ring

/-- The linear function of an integer matrix $m$ that gives the entry at place `n % 9` of $m g_s -
h_s m$, where `s = n / 9` and $g_s$, $h_s$ are the components `triple g s`, `triple h s` of the two
triples. -/
private def defect (g h : IntMat × IntMat × IntMat) (n : ℕ) :
    IntMat →ₗ[ℤ] ℤ where
  toFun m := entry (mulMat m (triple g (n / 9))) (n % 9) -
    entry (mulMat (triple h (n / 9)) m) (n % 9)
  map_add' a b := by
    rw [mulMat_add, add_mulMat, entry_add, entry_add]
    ring
  map_smul' z a := by
    rw [mulMat_smul, smul_mulMat, entry_smul, entry_smul]
    simp only [RingHom.id_apply, smul_eq_mul]
    ring

/-- The nine integer matrices with one entry $1$ and all others $0$, in the order of `entry`. -/
private def unitMats : List IntMat :=
  [((1, 0, 0), 0, 0), ((0, 1, 0), 0, 0), ((0, 0, 1), 0, 0), (0, (1, 0, 0), 0), (0, (0, 1, 0), 0),
    (0, (0, 0, 1), 0), (0, 0, (1, 0, 0)), (0, 0, (0, 1, 0)), (0, 0, (0, 0, 1))]

/-- Every integer matrix is an integral combination of `unitMats`. -/
private theorem mem_span_unitMats (m : IntMat) :
    m ∈ Submodule.span ℤ {x | x ∈ unitMats} := by
  have h (n : ℕ) (x : IntMat) (hx : unitMats[n]? = some x) :
      entry m n • x ∈ Submodule.span ℤ {x | x ∈ unitMats} :=
    Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_iff_getElem?.mpr ⟨n, hx⟩))
  have he : m = entry m 0 • ((1, 0, 0), 0, 0) + entry m 1 • ((0, 1, 0), 0, 0) +
      entry m 2 • ((0, 0, 1), 0, 0) + entry m 3 • (0, (1, 0, 0), 0) +
      entry m 4 • (0, (0, 1, 0), 0) + entry m 5 • (0, (0, 0, 1), 0) +
      entry m 6 • (0, 0, (1, 0, 0)) + entry m 7 • (0, 0, (0, 1, 0)) +
      entry m 8 • (0, 0, (0, 0, 1)) := by
    ext <;> simp [entry, triple]
  rw [he]
  exact add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (h 0 _ rfl)
    (h 1 _ rfl)) (h 2 _ rfl)) (h 3 _ rfl)) (h 4 _ rfl)) (h 5 _ rfl)) (h 6 _ rfl)) (h 7 _ rfl))
    (h 8 _ rfl)

/-- If $f(p)$ is nonzero and divides $f(a)$ for every $a$ in the list `l`, the list of the nonzero
matrices among $a - \frac{f(a)}{f(p)} p$ for $a$ in `l`; otherwise the list `l`. -/
private def eliminateOne (f : IntMat →ₗ[ℤ] ℤ) (p : IntMat) (l : List IntMat) : List IntMat :=
  if f p ≠ 0 ∧ ∀ a ∈ l, f p ∣ f a then
    (l.map fun a ↦ if f a = 0 then a else a - (f a / f p) • p).filter (· != 0)
  else l

/-- If the integer matrix $m$ is an integral combination of the list `l` and $f(m) = 0$, then $m$ is
an integral combination of the list `eliminateOne f p l`. -/
private theorem mem_span_eliminateOne (f : IntMat →ₗ[ℤ] ℤ) (p : IntMat) (l : List IntMat)
    {m : IntMat} (hm : m ∈ Submodule.span ℤ {x | x ∈ l}) (h : f m = 0) :
    m ∈ Submodule.span ℤ {x | x ∈ eliminateOne f p l} := by
  by_cases ht : f p ≠ 0 ∧ ∀ a ∈ l, f p ∣ f a
  · let S := Submodule.span ℤ {x | x ∈ eliminateOne f p l}
    have hp (a : IntMat) (ha : a ∈ l) : ∃ z ∈ S, f p • a = f p • z + f a • p := by
      let z := if f a = 0 then a else a - (f a / f p) • p
      have hz : z ∈ S := by
        by_cases he : z = 0
        · rw [he]
          exact S.zero_mem
        · apply Submodule.subset_span
          change z ∈ eliminateOne f p l
          rw [eliminateOne, ite_eq_left ht]
          exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a, ha, rfl⟩, bne_iff_ne.mpr he⟩
      refine ⟨z, hz, ?_⟩
      unfold z
      split
      · next h0 => rw [h0, zero_smul, add_zero]
      · rw [smul_sub, smul_smul, Int.mul_ediv_cancel' (ht.2 a ha), sub_add_cancel]
    obtain ⟨z, hz, he⟩ : ∃ z ∈ S, f p • m = f p • z + f m • p := by
      clear h
      induction hm using Submodule.span_induction with
      | mem a ha => exact hp a ha
      | zero => exact ⟨0, S.zero_mem, by simp⟩
      | add a b _ _ iha ihb =>
        obtain ⟨u, hu, he⟩ := iha
        obtain ⟨v, hv, hf⟩ := ihb
        exact ⟨u + v, S.add_mem hu hv, by rw [smul_add, he, hf, map_add, add_smul, smul_add]; abel⟩
      | smul r a _ ih =>
        obtain ⟨u, hu, he⟩ := ih
        refine ⟨r • u, S.smul_mem r hu, ?_⟩
        rw [smul_comm (f p) r, he, smul_add, smul_comm (f p) r, map_smul, smul_smul r (f a),
          smul_eq_mul]
    rw [h, zero_smul, add_zero] at he
    exact (smul_right_injective IntMat ht.1 he).symm ▸ hz
  · rwa [eliminateOne, ite_eq_right ht]

/-- The list obtained from `l` by one step `eliminateOne` for each number `n` in a list, one after
the other, with the linear function `defect g h (n / 9)` and the matrix at place `n % 9` of the
current list, or zero if there is none. -/
private def eliminate (g h : IntMat × IntMat × IntMat) : List ℕ → List IntMat → List IntMat
  | [], l => l
  | n :: ns, l => eliminate g h ns (eliminateOne (defect g h (n / 9)) (l[n % 9]?.getD 0) l)

/-- If $m g_s = h_s m$ for the components $g_s$, $h_s$ of two triples, then $m$ is an integral
combination of the list `eliminate g h ns unitMats`. -/
private theorem mem_span_eliminate {g h : IntMat × IntMat × IntMat} {m : IntMat}
    (he : ∀ s, mulMat m (triple g s) = mulMat (triple h s) m) (ns : List ℕ) :
    m ∈ Submodule.span ℤ {x | x ∈ eliminate g h ns unitMats} := by
  suffices ∀ l, m ∈ Submodule.span ℤ {x | x ∈ l} →
      m ∈ Submodule.span ℤ {x | x ∈ eliminate g h ns l} from this _ (mem_span_unitMats m)
  induction ns with
  | nil => exact fun _ h ↦ h
  | cons n ns ih =>
    intro l hl
    refine ih _ (mem_span_eliminateOne _ _ _ hl ?_)
    change entry _ _ - entry _ _ = 0
    rw [he, sub_self]

/-- All sums $n_1 a_1 + \dots + n_r a_r$ with natural numbers $n_i < d$, for a list $a_1, \dots,
a_r$ of integer matrices. -/
private def combinations (d : ℕ) : List IntMat → List IntMat
  | [] => [0]
  | a :: l => (List.range d).flatMap fun (n : ℕ) ↦ (combinations d l).map ((n : ℤ) • a + ·)

/-- For $d > 0$, every integral combination of a list of integer matrices is congruent modulo $d$ to
one of the sums in `combinations d l`. -/
private theorem exists_combination {d : ℕ} (hd : 0 < d) (l : List IntMat) {m : IntMat}
    (hm : m ∈ Submodule.span ℤ {x | x ∈ l}) :
    ∃ u ∈ combinations d l, ∃ v : IntMat, m = u + (d : ℤ) • v := by
  induction l generalizing m with
  | nil =>
    have : m = 0 := by simpa using hm
    exact ⟨0, by simp [combinations], 0, by simp [this]⟩
  | cons a l ih =>
    have h : {x | x ∈ a :: l} = insert a {x | x ∈ l} := by
      ext
      simp
    rw [h, Submodule.mem_span_insert] at hm
    obtain ⟨z, b, hb, rfl⟩ := hm
    obtain ⟨u, hu, v, rfl⟩ := ih hb
    have h0 : (0 : ℤ) < d := by exact_mod_cast hd
    have h1 := Int.emod_nonneg z h0.ne'
    have h2 := Int.emod_lt_of_pos z h0
    refine ⟨((z % d).toNat : ℤ) • a + u, List.mem_flatMap.mpr ⟨(z % d).toNat,
      List.mem_range.mpr (by omega), List.mem_map.mpr ⟨u, hu, rfl⟩⟩, (z / d) • a + v, ?_⟩
    rw [Int.toNat_of_nonneg h1, smul_add, smul_smul, Int.emod_def, sub_smul]
    abel

/-! ### Linear forms that vanish on coboundaries -/

/-- The vector $\sum_s (h_s^{\mathsf T} f_s - f_s)$, where $h_0, h_1, h_2$ are the components of the
triple `h` and $f_0, f_1, f_2$ are the columns of `f`. -/
private def formOnCoboundaries (h : IntMat × IntMat × IntMat) (f : IntMat) : IntVec :=
  let dual (m : IntMat) (a : IntVec) : IntVec := (dotVec a m.1, dotVec a m.2.1, dotVec a m.2.2)
  dual h.1 f.1 - f.1 + (dual h.2.1 f.2.1 - f.2.1) + (dual h.2.2 f.2.2 - f.2.2)

/-- `intForm f` is additive in the sequence. -/
private theorem intForm_add (f : IntMat) (y z : ℕ → IntVec) :
    intForm f (y + z) = intForm f y + intForm f z := by
  simp [intForm, dotVec]
  ring

/-- If $y_0$, $y_1$ and $y_2$ are divisible by $12$, so is the value of `intForm f` at $y$. -/
private theorem twelve_dvd_intForm (f : IntMat) {y : ℕ → IntVec} (hy : ∀ s < 3, TwelveDvd (y s)) :
    12 ∣ intForm f y := by
  have h (a : IntVec) {b : IntVec} (hb : TwelveDvd b) : 12 ∣ dotVec a b :=
    dvd_add (dvd_add (dvd_mul_of_dvd_right hb.1 _) (dvd_mul_of_dvd_right hb.2.1 _))
      (dvd_mul_of_dvd_right hb.2.2 _)
  exact dvd_add (dvd_add (h _ (hy 0 (by simp))) (h _ (hy 1 (by simp)))) (h _ (hy 2 (by simp)))

/-- Let `formOnCoboundaries h f = 0`. If $\frac{1}{12} y_s + w - h_s w \in \mathbb{Z}^3$ for $s = 0,
1, 2$, then the value of `intForm f` at $y$ is divisible by $12$. -/
private theorem twelve_dvd_intForm_of_mem {h : IntMat × IntMat × IntMat} {f : IntMat}
    (hf : formOnCoboundaries h f = 0) {w : ℝ³} {y : ℕ → IntVec}
    (hy : ∀ s < 3, twelfth (y s) + w - toLin (triple h s) w ∈ intLattice) : 12 ∣ intForm f y := by
  have h1 : realForm f (fun s ↦ toLin (triple h s) w - w) = 0 := by
    obtain ⟨e₁, e₂, e₃⟩ : (formOnCoboundaries h f).1 = 0 ∧ (formOnCoboundaries h f).2.1 = 0 ∧
        (formOnCoboundaries h f).2.2 = 0 := by simp [hf]
    have e₁ := congrArg (Int.cast : ℤ → ℝ) e₁
    have e₂ := congrArg (Int.cast : ℤ → ℝ) e₂
    have e₃ := congrArg (Int.cast : ℤ → ℝ) e₃
    simp [formOnCoboundaries, dotVec] at e₁ e₂ e₃
    simp [realForm, realDot, toLin, triple]
    linear_combination w 0 * e₁ + w 1 * e₂ + w 2 * e₃
  have h2 : realForm f (fun s ↦ twelfth (y s) + w - toLin (triple h s) w) = intForm f y / 12 := by
    have : (fun s ↦ twelfth (y s) + w - toLin (triple h s) w) =
        (fun s ↦ twelfth (y s)) - fun s ↦ toLin (triple h s) w - w := by
      funext s
      simp only [Pi.sub_apply]
      abel
    rw [this, realForm_sub, h1, sub_zero, realForm_twelfth]
  obtain ⟨n₀, h₀⟩ := exists_realDot_eq (hy 0 (by simp)) f.1
  obtain ⟨n₁, h₁⟩ := exists_realDot_eq (hy 1 (by simp)) f.2.1
  obtain ⟨n₂, h₂⟩ := exists_realDot_eq (hy 2 (by simp)) f.2.2
  simp only [realForm, h₀, h₁, h₂] at h2
  rw [eq_div_iff (by norm_num)] at h2
  refine ⟨n₀ + n₁ + n₂, ?_⟩
  have h2 : (n₀ + n₁ + n₂) * 12 = intForm f y := by exact_mod_cast h2
  rw [← h2, mul_comm]

/-! ### The comparison of two point groups -/

/-- The triple of the matrices `generator l s` for `s = 0, 1, 2`. -/
private def generators (l : ℕ) : IntMat × IntMat × IntMat :=
  (generator l 0, generator l 1, generator l 2)

/-- The rows `i < 230` of `rowTable` that refer to the `k`-th entry of `pointGroupTable`. -/
private def rowsOf (k : ℕ) : List ℕ := (List.range 230).filter (groupIndex · == k)

/-- All triples $(r, y, z)$ with $y$, $z$ in the list `A` such that $y$ and $z$ have the same `kind`
as $h_1$ and $h_2$, and the products $r y$, $r z$ and $y z$ have the same `kind` as $h_0 h_1$, $h_0
h_2$ and $h_1 h_2$, where $h_0, h_1, h_2$ are the components of `h`. -/
private def options (A : List IntMat) (h : IntMat × IntMat × IntMat) (r : IntMat) :
    List (IntMat × IntMat × IntMat) :=
  ((A.filter (kind · == kind h.2.1)).flatMap fun y ↦
    (A.filter (kind · == kind h.2.2)).map fun z ↦ (r, y, z)).filter fun g ↦
      kind (mulMat g.1 g.2.1) == kind (mulMat h.1 h.2.1) &&
        kind (mulMat g.1 g.2.2) == kind (mulMat h.1 h.2.2) &&
          kind (mulMat g.2.1 g.2.2) == kind (mulMat h.2.1 h.2.2)

/-- The integer vector $m x_s - x_s^{\prime}$, where $x_s$ is the vector of row `i` for the matrix
`triple g s` and $x_s^{\prime}$ that of row `j` for the matrix `triple h s`. -/
private def difference (i j : ℕ) (g h : IntMat × IntMat × IntMat) (m : IntMat) (s : ℕ) : IntVec :=
  mulVec m (rowNumerator i (triple g s)) - rowNumerator j (triple h s)

/-- The check of data `(d, ns)` for two triples `g`, `h` of matrices, lists `I`, `J` of rows and a
list `F` of integer matrices: `d` is positive; and each matrix `m` of `combinations d (eliminate g h
ns unitMats)` with determinant congruent to $1$ modulo `d` satisfies, for every row `i` of `I`, that
`d` times the vectors of row `i` for the components of `g` are divisible by $12$, and that for every
row `j` of `J` other than `i` some `f` in `F` has a value of `intForm f` at `difference i j g h m`
that is not divisible by $12$. -/
private def solutionOK (F : List IntMat) (I J : List ℕ) (g h : IntMat × IntMat × IntMat)
    (e : ℕ × List ℕ) : Bool :=
  decide (0 < e.1) && (combinations e.1 (eliminate g h e.2 unitMats)).all fun m ↦
    (detMat m - 1) % e.1 != 0 || I.all fun i ↦
      ([0, 1, 2].all fun s ↦ decide (TwelveDvd ((e.1 : ℤ) • rowNumerator i (triple g s)))) &&
        J.all fun j ↦ i == j || F.any fun f ↦ intForm f (difference i j g h m) % 12 != 0

/-- $\det(u + d v)$ is congruent to $\det(u)$ modulo $d$, for integer matrices $u$, $v$ and an
integer $d$. -/
private theorem detMat_add_smul (u v : IntMat) (d : ℤ) :
    ∃ n, detMat (u + d • v) = detMat u + d * n := by
  have h (x y : ℤ) : x ≡ x + d • y [ZMOD d] := Int.modEq_iff_add_fac.mpr ⟨y, by simp⟩
  refine Int.modEq_iff_add_fac.mp ?_
  simp only [detMat, detVec, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  repeat' first
    | apply h
    | apply Int.ModEq.sub
    | apply Int.ModEq.add
    | apply Int.ModEq.mul

/-- Let some data pass `solutionOK` for `F`, `I`, `J`, `g` and `h`, and let $i$ be a row of `I` and
$j$ a row of `J`. If an integer matrix $m$ of determinant $1$ satisfies $m g_s = h_s m$ for all $s$,
and for every `f` in `F` the value of `intForm f` at `difference i j g h m` is divisible by $12$,
then $i = j$. -/
private theorem eq_of_solutionOK {F : List IntMat} {I J : List ℕ} {g h : IntMat × IntMat × IntMat}
    {e : ℕ × List ℕ} (he : solutionOK F I J g h e = true) {i j : ℕ} (hi : i ∈ I) (hj : j ∈ J)
    {m : IntMat} (hm : detMat m = 1) (hg : ∀ s, mulMat m (triple g s) = mulMat (triple h s) m)
    (hF : ∀ f ∈ F, 12 ∣ intForm f (difference i j g h m)) : i = j := by
  rw [solutionOK, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨hd, hs⟩ := he
  obtain ⟨u, hu, v, rfl⟩ := exists_combination hd _ (mem_span_eliminate hg e.2)
  have h1 := List.all_eq_true.mp hs u hu
  rw [Bool.or_eq_true, bne_iff_ne] at h1
  have h2 : (detMat u - 1) % e.1 = 0 := by
    obtain ⟨n, hn⟩ := detMat_add_smul u v e.1
    rw [hn] at hm
    exact Int.emod_eq_zero_of_dvd ⟨-n, by linarith⟩
  have h1 := h1.resolve_left (not_not.mpr h2)
  have h1 := List.all_eq_true.mp h1 i hi
  rw [Bool.and_eq_true] at h1
  have h3 := List.all_eq_true.mp h1.2 j hj
  rw [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h3
  refine h3.resolve_right ?_
  rintro ⟨f, hf, hne⟩
  refine bne_iff_ne.mp hne (Int.emod_eq_zero_of_dvd ?_)
  have h4 : difference i j g h (u + (e.1 : ℤ) • v) = difference i j g h u +
      fun s ↦ mulVec v ((e.1 : ℤ) • rowNumerator i (triple g s)) := by
    funext s
    simp only [difference, Pi.add_apply]
    ext <;> simp [mulVec] <;> ring
  have h5 := hF f hf
  rw [h4, intForm_add] at h5
  refine (Int.dvd_add_left (twelve_dvd_intForm f fun s hs ↦ (of_decide_eq_true
    (List.all_eq_true.mp h1.1 s ?_)).mulVec v)).mp h5
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- The check of data `(R, cover, proofs)` for the entries `k` and `l` of `pointGroupTable` and a
list `F` of integer matrices. Let `A` be the list of matrices of entry `k` and `h` the triple of
generators of entry `l`. For each matrix `x` of `A` with the `kind` of the first component of `h`,
the list `cover` holds places of matrices `a` and `r` of `A` with `det a = 1` and `a r = x a`, the
place of `r` being in `R`. For each triple `g` of `options A h r`, where the place of `r` runs
through `R`, the list `proofs` holds data that pass `solutionOK` for the rows of entry `k` and those
of entry `l`. -/
private def pairOK (F : List IntMat) (k l : ℕ)
    (e : List ℕ × List (ℕ × ℕ) × List (ℕ × List ℕ)) : Bool :=
  let A := pointGroup k
  let h := generators l
  let X := A.filter (kind · == kind h.1)
  let G := e.1.flatMap fun r ↦ options A h (A[r]?.getD oneMat)
  X.length == e.2.1.length && ((X.zip e.2.1).all fun p ↦ e.1.contains p.2.2 &&
    match A[p.2.1]?, A[p.2.2]? with
    | some a, some r => detMat a == 1 && mulMat a r == mulMat p.1 a
    | _, _ => false) && G.length == e.2.2.length &&
  (G.zip e.2.2).all fun p ↦ solutionOK F (rowsOf k) (rowsOf l) p.1 h p.2

/-- If two lists have the same length, every member of the first occurs in the list of pairs of
their members at the same places. -/
private theorem exists_mem_zip {α β : Type} {L : List α} {L' : List β} (h : L.length = L'.length)
    {a : α} (ha : a ∈ L) : ∃ b, (a, b) ∈ L.zip L' := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  exact ⟨_, List.mem_iff_getElem?.mpr
    ⟨i, List.getElem?_zip_eq_some.mpr ⟨hi, List.getElem?_eq_getElem (h ▸ hlt)⟩⟩⟩

/-- A row `i < 230` is among the rows of its point group. -/
private theorem mem_rowsOf {i : ℕ} (hi : i < 230) : i ∈ rowsOf (groupIndex i) :=
  List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simp⟩

/-- Let `i` and `j` be rows whose point groups are the entries `k` and `l` of `pointGroupTable`, let
`formOnCoboundaries` vanish for the generators of entry `l` and every `f` in `F`, and let some data
pass `pairOK F k l`. If $\det(m) = 1$ and $x \mapsto m x + w$ carries row `i` to row `j` in the
sense of `IsConjugation`, then `i = j`. -/
private theorem eq_of_pairOK {F : List IntMat} {i j : ℕ} (hi : i < 230) (hj : j < 230)
    (hF : ∀ f ∈ F, formOnCoboundaries (generators (groupIndex j)) f = 0)
    {e : List ℕ × List (ℕ × ℕ) × List (ℕ × List ℕ)}
    (he : pairOK F (groupIndex i) (groupIndex j) e = true) {m : IntMat} {w : ℝ³}
    (hm : detMat m = 1) (h : IsConjugation (rowMatrices i) (rowCocycle i) j m w) : i = j := by
  simp only [pairOK, Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨⟨⟨hX, hc⟩, hG⟩, hs⟩ := he
  have hgen (s : ℕ) : triple (generators (groupIndex j)) s ∈ rowMatrices j := by
    unfold triple generators
    split_ifs <;> exact generator_mem (groupIndex_lt hj) _
  obtain ⟨x, hx, hx'⟩ := exists_mulMat_eq hi hm h (hgen 0)
  obtain ⟨p, hp⟩ := exists_mem_zip hX (List.mem_filter.mpr
    ⟨hx, beq_iff_eq.mpr (kind_eq_of_conj hm hx')⟩)
  have h1 := List.all_eq_true.mp hc _ hp
  rw [Bool.and_eq_true, List.contains_iff_mem] at h1
  obtain ⟨hr, h1⟩ := h1
  dsimp only at h1
  split at h1
  swap
  · contradiction
  next a r ha hr' =>
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h1
  have hc := h.comp_inner hi (List.mem_iff_getElem?.mpr ⟨_, ha⟩) h1.1
  have hdet : detMat (mulMat m a) = 1 := by rw [detMat_mulMat, hm, h1.1, one_mul]
  choose g hgA hg using fun s ↦ exists_mulMat_eq hi hdet hc (hgen s)
  obtain hg0 : g 0 = r := by
    refine mulMat_left_cancel hdet ((hg 0).trans ?_)
    rw [mulMat_assoc m a r, h1.2, ← mulMat_assoc m x a, hx', mulMat_assoc]
  have hg' (s : ℕ) : mulMat (mulMat m a) (triple (g 0, g 1, g 2) s) =
      mulMat (triple (generators (groupIndex j)) s) (mulMat m a) := by
    unfold triple
    split_ifs
    · exact hg 0
    · exact hg 1
    · exact hg 2
  have hpair (s t : ℕ) : kind (mulMat (g s) (g t)) = kind (mulMat
      (triple (generators (groupIndex j)) s) (triple (generators (groupIndex j)) t)) :=
    kind_eq_of_conj hdet (by rw [← mulMat_assoc, hg, mulMat_assoc, hg, mulMat_assoc])
  have hmem : (g 0, g 1, g 2) ∈ e.1.flatMap fun r ↦ options (pointGroup (groupIndex i))
      (generators (groupIndex j)) ((pointGroup (groupIndex i))[r]?.getD oneMat) := by
    refine List.mem_flatMap.mpr ⟨p.2, hr, ?_⟩
    rw [hr', Option.getD_some, ← hg0]
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨g 1, List.mem_filter.mpr ⟨hgA 1,
      beq_iff_eq.mpr (kind_eq_of_conj hdet (hg 1))⟩, List.mem_map.mpr ⟨g 2, List.mem_filter.mpr
        ⟨hgA 2, beq_iff_eq.mpr (kind_eq_of_conj hdet (hg 2))⟩, rfl⟩⟩, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨hpair 0 1, hpair 0 2⟩, hpair 1 2⟩
  obtain ⟨q, hq⟩ := exists_mem_zip hG hmem
  refine eq_of_solutionOK (List.all_eq_true.mp hs _ hq) (mem_rowsOf hi) (mem_rowsOf hj) hdet hg'
    fun f hf ↦ twelve_dvd_intForm_of_mem (hF f hf) (w := toLin m (rowCocycle i a) + w) fun s hs ↦ ?_
  obtain ⟨b, -, hb, hd⟩ := hc.exists_mem (triple (g 0, g 1, g 2) s) (by
    unfold triple
    split_ifs <;> exact hgA _)
  obtain rfl := mulMat_right_cancel hdet (hb.symm.trans (hg' s))
  rw [difference, twelfth_sub, ← toLin_twelfth]
  convert hd using 1
  simp only [rowCocycle]
  abel

/-! ### The tables -/

/-- For each entry of `pointGroupTable`, the codes (for `balancedMat 9`) of integer matrices `f` for
which `formOnCoboundaries` vanishes for the generators of the entry. This is checked by `forms_ok`.
-/
private def formTable : List (List ℕ) :=
  [[81], [81], [59049], [81], [81], [81, 729], [59049], [59049], [], [81], [], [],
    [81, 6561, 5833], [81], [59786], [], [100], [], [51031], [81], [66177], [], [118747], [5833],
    [9, 81], [81], [], [81, 6561, 59049, 5833], [59049, 81], [59049, 5833], [59049, 5833], [5185],
    [59049, 737, 6633], [5833], [], [], [81], [81], [59049], [], [], [],
    [59049, 4782969, 737, 6633, 4251529, 344373849], [59049, 344373849, 33487345],
    [59049, 5833, 348626106], [4782969], [81, 5833], [81, 9], [7370], [891], [81, 9, 59049],
    [81, 7299], [59697, 12465], [132516], [59697], [59697], [81], [59697], [59697], [81, 59049],
    [59697], [59049, 4252257, 4251529, 349156818], [382637529, 378399114], [46018], [1044], [81],
    [472473, 344432817], [81, 71514], [112194], [118099], [59697, 46018], [112257], [81, 5833]]

/-- A list of members `(l, k, R, cover, proofs)`, where the data `(R, cover, proofs)` are those of
the check `pairOK` for the entries `k` and `l` of `pointGroupTable` and the forms of entry `l`. -/
private def comparisonTable :
    List (ℕ × ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × List ℕ)) :=
  [(0, 0, [1, 2], [(0, 1), (0, 2)], [(3, [1, 22, 46, 58, 66, 9]), (3, [9, 19, 48, 58, 66, 0])]),
    (0, 11, [1, 2], [(0, 1), (0, 2)], [(3, [9, 19, 37, 47, 63, 0]), (3, [9, 19, 36, 47, 64, 0])]),
    (1, 1, [1, 3], [(0, 1), (0, 3)], [(4, [1, 9, 18, 47, 56, 65]), (4, [1, 9, 18, 47, 56, 65])]),
    (2, 2, [1], [(0, 1), (4, 1), (2, 1)], [(3, [1, 60, 83, 148, 27, 45, 100]), (3, [1, 60, 149, 46,
     102, 81, 27])]),
    (2, 3, [2], [(0, 2), (1, 2), (3, 2)], [(3, [23, 60, 128, 148, 1, 11, 90]), (3, [23, 60, 101,
     148, 1, 11, 81])]),
    (2, 17, [1], [(0, 1), (4, 1), (2, 1)], [(3, [1, 119, 29, 39, 47, 81, 99]), (3, [1, 149, 29, 38,
     47, 81, 99])]),
    (3, 3, [1], [(0, 1), (2, 1)], [(3, [84, 1, 102, 46, 9, 56, 64]), (3, [90, 127, 21, 0, 9, 56,
     64]), (3, [1, 120, 9, 20, 99, 56, 64])]),
    (3, 17, [2], [(0, 2), (1, 2)], [(3, [9, 19, 36, 47, 64, 92, 0]), (3, [9, 19, 36, 47, 64, 82,
     0]), (3, [9, 19, 36, 47, 64, 81, 0])]),
    (4, 4, [1, 5], [(0, 1), (0, 5)], [(6, [47, 22, 67, 58, 1, 9]), (6, [23, 47, 67, 58, 9, 0])]),
    (5, 5, [1, 5], [(0, 1), (0, 5), (2, 1)], [(4, [20, 91, 48, 121, 57, 109, 127]), (4, [20, 91,
     48, 121, 57, 109, 127])]),
    (6, 6, [1, 3], [(0, 1), (0, 3), (1, 3), (2, 1), (4, 1), (2, 3)], [(6, [1, 60, 83, 127, 101,
     137, 27]), (6, [1, 60, 103, 46, 138, 81, 27]), (6, [61, 128, 22, 139, 10, 82, 0]), (6, [61,
     104, 20, 139, 10, 90, 0])]),
    (7, 7, [1], [(0, 1), (2, 1), (8, 1), (4, 1), (10, 1), (5, 1)], [(4, [10, 29, 39, 47, 82, 90,
     99, 126]), (4, [10, 29, 39, 47, 82, 90, 99, 118]), (4, [10, 29, 39, 47, 82, 90, 99, 118]), (4,
     [10, 29, 39, 47, 82, 90, 99, 126])]),
    (9, 9, [1], [(0, 1)], [(2, [20, 49, 58, 67])]),
    (12, 12, [1, 2, 3], [(0, 1), (0, 2), (0, 3)], [(2, [20, 49, 58, 67, 91, 109]), (2, [20, 49, 58,
     67, 81, 119]), (2, [20, 29, 38, 77, 91, 137]), (2, [20, 29, 38, 77, 81, 147]), (2, [0, 9, 48,
     77, 119, 137]), (2, [0, 9, 48, 77, 109, 147])]),
    (13, 13, [1], [(0, 1)], [(2, [20, 103, 58, 139, 82, 90]), (2, [20, 103, 58, 139, 82, 90])]),
    (14, 14, [1, 2, 3], [(0, 1), (0, 2), (0, 3)], [(2, [1, 91, 39, 47, 109, 27]), (2, [108, 0, 36,
     118, 46, 27]), (2, [1, 91, 39, 47, 108, 27]), (2, [108, 0, 39, 47, 117, 27]), (2, [10, 0, 27,
     118, 55, 108]), (2, [10, 110, 120, 128, 0, 27])]),
    (14, 15, [1, 2, 3], [(0, 1), (0, 2), (0, 3)], [(2, [1, 60, 81, 90, 28, 36]), (2, [1, 60, 81,
     90, 37, 27]), (2, [11, 19, 95, 0, 108, 27]), (2, [11, 19, 81, 118, 28, 2]), (2, [11, 19, 29,
     94, 0, 108]), (2, [11, 19, 29, 81, 3, 118])]),
    (16, 16, [1, 3], [(0, 1), (0, 3)], [(2, [41, 30, 2, 18, 9, 63]), (2, [41, 30, 2, 18, 63, 9])]),
    (18, 18, [1, 3, 5], [(0, 1), (0, 3), (1, 3), (0, 5), (2, 1)], [(2, [11, 40, 85, 56, 91, 99,
     63]), (2, [11, 40, 110, 84, 99, 64, 90]), (2, [41, 111, 0, 19, 83, 9, 144]), (2, [41, 111, 0,
     19, 83, 9, 90])]),
    (19, 19, [1], [(0, 1), (5, 1), (2, 1)], [(2, [20, 83, 122, 48, 100, 110, 90, 126]), (2, [20,
     83, 122, 48, 100, 110, 90, 126]), (2, [20, 83, 122, 48, 100, 110, 90, 126]), (2, [20, 86, 129,
     48, 108, 92, 99, 117]), (2, [20, 83, 122, 48, 100, 110, 90, 126]), (2, [20, 86, 129, 48, 108,
     92, 99, 117]), (2, [20, 86, 129, 48, 108, 92, 99, 117]), (2, [20, 86, 129, 48, 108, 92, 99,
     117])]),
    (20, 20, [1, 3], [(0, 1), (0, 3), (5, 1), (8, 1), (8, 3), (2, 3), (5, 3), (2, 1)], [(2, [78,
     60, 84, 1, 120, 46, 9, 18]), (2, [78, 60, 81, 91, 0, 9, 19, 45]), (2, [78, 60, 1, 121, 46, 128,
     9, 18]), (2, [78, 60, 84, 121, 0, 9, 18, 45]), (2, [78, 60, 81, 12, 91, 20, 0, 45]), (2, [78,
     60, 9, 91, 20, 99, 0, 45])]),
    (20, 21, [2, 5], [(0, 2), (6, 2), (3, 2), (0, 5), (1, 2), (3, 5), (1, 5), (6, 5)], [(2, [1,
     110, 38, 9, 90, 28, 20, 117]), (2, [1, 9, 29, 39, 82, 45, 19, 99]), (2, [1, 83, 9, 90, 27, 38,
     19, 99]), (2, [9, 46, 109, 75, 127, 20, 0, 117]), (2, [9, 46, 0, 18, 27, 117, 36, 81]), (2, [9,
     46, 82, 77, 21, 0, 27, 99])]),
    (22, 22, [1, 5], [(0, 1), (0, 5), (1, 5), (2, 1), (8, 1), (4, 1), (10, 1), (5, 1), (3, 5)],
     [(2, [1, 42, 86, 91, 120, 136, 27, 45]), (2, [1, 42, 86, 91, 99, 109, 118, 126]), (2, [1, 42,
     83, 120, 99, 147, 28, 45]), (2, [1, 42, 135, 149, 82, 28, 90, 99])]),
    (22, 23, [4, 6], [(0, 4), (1, 4), (0, 6), (3, 4), (1, 6), (3, 6), (6, 4), (2, 4), (5, 4)], [(2,
     [10, 120, 19, 127, 0, 54, 81, 99]), (2, [10, 91, 75, 20, 99, 109, 83, 0]), (2, [10, 66, 91, 20,
     155, 99, 109, 0]), (2, [10, 91, 21, 99, 0, 129, 54, 108])]),
    (23, 23, [1], [(0, 1), (21, 1), (11, 1), (16, 1), (5, 1), (10, 1), (6, 1), (2, 1)], [(2, [16,
     37, 119, 127, 3, 18, 100, 27]), (2, [16, 37, 90, 0, 155, 20, 45, 27]), (2, [16, 37, 1, 90, 100,
     117, 128, 18])]),
    (24, 24, [1], [(0, 1)], [(2, [10, 19, 28, 57])]),
    (25, 25, [1], [(0, 1)], [(2, [1, 9, 18, 57])]),
    (27, 27, [1], [(0, 1)], [(2, [20, 49, 58, 67, 91, 109]), (2, [20, 49, 58, 67, 81, 119])]),
    (28, 28, [1], [(0, 1)], [(2, [20, 103, 58, 139, 82, 90]), (2, [20, 103, 58, 139, 82, 90])]),
    (29, 29, [1], [(0, 1)], [(2, [91, 10, 109, 30, 38, 46])]),
    (30, 30, [1], [(0, 1)], [(2, [118, 1, 39, 47, 108, 27]), (2, [1, 81, 119, 128, 36, 27])]),
    (30, 31, [1], [(0, 1)], [(2, [1, 60, 81, 90, 28, 36]), (2, [1, 60, 81, 90, 37, 27])]),
    (31, 31, [1], [(0, 1)], [(2, [1, 42, 82, 99, 108, 27]), (2, [1, 42, 82, 99, 28, 108])]),
    (32, 32, [1], [(0, 1)], [(2, [101, 130, 139, 148])]),
    (33, 33, [1], [(0, 1)], [(2, [91, 110, 120, 128])]),
    (36, 36, [1], [(0, 1), (5, 1), (2, 1)], [(2, [1, 9, 18, 57, 81, 109, 126]), (2, [1, 9, 18, 57,
     83, 91, 99])]),
    (36, 37, [1], [(0, 1), (5, 1), (2, 1)], [(3, [47, 129, 0, 27, 56, 99, 136]), (3, [47, 83, 0,
     27, 56, 99, 136])]),
    (36, 38, [2], [(0, 2), (1, 2), (3, 2)], [(3, [23, 30, 58, 100, 108, 0, 136]), (3, [23, 30, 58,
     83, 90, 0, 136])]),
    (37, 37, [1], [(0, 1), (5, 1), (2, 1)], [(2, [1, 46, 82, 101, 27, 56, 145]), (2, [1, 46, 102,
     58, 147, 81, 27])]),
    (37, 38, [2], [(0, 2), (1, 2), (3, 2)], [(3, [1, 12, 21, 127, 57, 146, 90]), (3, [1, 12, 21,
     100, 57, 146, 81])]),
    (38, 38, [1, 3], [(0, 1), (0, 3)], [(2, [84, 1, 148, 58, 9, 20, 45]), (2, [90, 149, 59, 0, 10,
     20, 45]), (2, [150, 60, 1, 120, 9, 20, 45]), (2, [84, 149, 59, 0, 9, 18, 46]), (2, [90, 12,
     148, 58, 0, 18, 46]), (2, [150, 60, 9, 90, 1, 18, 46])]),
    (39, 40, [1, 5], [(0, 1), (0, 5)], [(3, [2, 9, 18, 57, 66, 27]), (3, [27, 36, 45, 57, 66, 0])]),
    (42, 42, [1], [(0, 1)], [(2, [101, 130, 139, 148, 172, 190]), (2, [101, 130, 139, 148, 162,
     200]), (2, [101, 110, 119, 158, 172, 218]), (2, [101, 110, 119, 158, 162, 228]), (2, [81, 90,
     129, 158, 200, 218]), (2, [81, 90, 129, 158, 190, 228])]),
    (43, 43, [1], [(0, 1)], [(2, [101, 184, 139, 220, 163, 171]), (2, [101, 184, 139, 220, 163,
     171])]),
    (44, 44, [1, 6, 7], [(0, 1), (0, 6), (0, 7)], [(2, [118, 1, 39, 47, 108, 27]), (2, [1, 81, 119,
     128, 36, 27]), (2, [10, 120, 129, 0, 27, 108]), (2, [10, 0, 27, 108, 118, 54]), (2, [118, 1,
     39, 47, 28, 108]), (2, [1, 81, 39, 47, 117, 27])]),
    (44, 45, [1, 6, 7], [(0, 1), (0, 6), (0, 7)], [(2, [1, 60, 81, 90, 28, 36]), (2, [1, 60, 81,
     90, 37, 27]), (2, [11, 19, 29, 108, 3, 118]), (2, [11, 19, 29, 94, 0, 108]), (2, [11, 19, 95,
     0, 28, 108]), (2, [11, 19, 86, 0, 118, 28])]),
    (45, 45, [1, 6, 7], [(0, 1), (0, 6), (0, 7)], [(2, [1, 42, 163, 180, 189, 27]), (2, [1, 42,
     163, 180, 28, 189]), (2, [31, 10, 162, 219, 0, 189]), (2, [31, 10, 163, 180, 2, 189]), (2, [10,
     163, 180, 189, 36, 1]), (2, [10, 162, 220, 38, 0, 189])]),
    (46, 46, [1, 5, 7], [(0, 1), (0, 5), (0, 7)], [(2, [20, 91, 48, 121, 57, 109, 127]), (2, [20,
     91, 48, 121, 57, 109, 127]), (2, [20, 91, 28, 111, 37, 129, 118]), (2, [20, 91, 28, 111, 37,
     129, 118])]),
    (47, 47, [1], [(0, 1), (3, 1)], [(2, [10, 83, 19, 101, 56, 137, 90]), (2, [10, 83, 19, 101, 56,
     137, 90])]),
    (48, 48, [1, 5, 7], [(0, 1), (0, 5), (0, 7)], [(2, [11, 40, 110, 84, 99, 144, 63]), (2, [11,
     40, 85, 56, 99, 64, 90]), (2, [23, 70, 99, 2, 82, 10, 90]), (2, [23, 70, 99, 2, 82, 90, 9])]),
    (48, 49, [1, 5, 7], [(0, 1), (0, 5), (0, 7)], [(2, [6, 41, 11, 23, 81, 127, 118]), (2, [6, 41,
     11, 23, 90, 101, 82]), (2, [3, 70, 11, 21, 90, 100, 82]), (2, [3, 70, 11, 21, 81, 110, 118])]),
    (49, 49, [1, 5, 7], [(0, 1), (0, 5), (0, 7)], [(2, [6, 15, 111, 121, 91, 128, 18]), (2, [6, 15,
     84, 121, 129, 18, 90]), (2, [3, 12, 85, 131, 120, 18, 90]), (2, [3, 12, 112, 131, 91, 119,
     18])]),
    (50, 50, [1], [(0, 1), (2, 1)], [(2, [10, 83, 19, 101, 56, 137, 90]), (2, [10, 83, 19, 101, 56,
     137, 90])]),
    (51, 51, [1, 3], [(0, 1), (0, 3), (2, 3), (2, 1)], [(2, [3, 68, 83, 21, 91, 99, 9]), (2, [3,
     68, 83, 21, 99, 10, 90]), (2, [39, 112, 0, 19, 83, 90, 9]), (2, [39, 112, 0, 19, 83, 144,
     9])]),
    (52, 52, [1], [(0, 1)], [(2, [82, 90, 99, 128, 137, 146]), (2, [82, 90, 99, 128, 137, 146])]),
    (53, 53, [1], [(0, 1)], [(2, [87, 111, 121, 129, 91, 99]), (2, [84, 113, 121, 129, 91, 99])]),
    (54, 54, [1], [(0, 1), (8, 1), (5, 1)], [(2, [10, 29, 39, 47, 82, 90, 99]), (2, [10, 29, 39,
     47, 82, 90, 99])]),
    (54, 55, [1], [(0, 1), (8, 1), (5, 1)], [(3, [10, 27, 68, 81, 91, 36, 136]), (3, [10, 27, 68,
     81, 90, 37, 136])]),
    (54, 56, [3], [(0, 3), (5, 3), (4, 3)], [(3, [0, 112, 18, 9, 66, 81, 136]), (3, [0, 82, 11, 18,
     66, 90, 136])]),
    (55, 55, [1], [(0, 1), (8, 1), (5, 1)], [(2, [1, 60, 83, 139, 27, 45, 100]), (2, [1, 60, 140,
     46, 102, 81, 27])]),
    (55, 56, [3], [(0, 3), (5, 3), (4, 3)], [(3, [61, 141, 10, 19, 129, 82, 0]), (3, [61, 141, 10,
     19, 102, 90, 0])]),
    (56, 56, [1], [(0, 1), (3, 1), (4, 1)], [(2, [1, 46, 82, 101, 27, 56, 136]), (2, [1, 46, 102,
     58, 138, 81, 27])]),
    (57, 57, [1], [(0, 1), (8, 1), (5, 1)], [(2, [1, 60, 83, 102, 46, 146, 27]), (2, [1, 60, 127,
     102, 147, 81, 27])]),
    (57, 58, [2], [(0, 2), (3, 2), (7, 2)], [(3, [23, 60, 128, 148, 1, 11, 90]), (3, [23, 60, 101,
     148, 1, 11, 81])]),
    (58, 58, [1], [(0, 1), (2, 1)], [(2, [23, 47, 59, 67, 83, 1, 9]), (2, [23, 47, 59, 67, 1, 119,
     9]), (2, [23, 47, 59, 67, 90, 0, 9])]),
    (59, 59, [1, 3], [(0, 1), (0, 3), (5, 3), (2, 1), (5, 1), (2, 3)], [(6, [1, 46, 82, 101, 146,
     56, 27]), (6, [1, 46, 102, 147, 57, 81, 27]), (6, [128, 22, 148, 58, 10, 82, 0]), (6, [104, 20,
     148, 58, 10, 90, 0])]),
    (60, 60, [1], [(0, 1)], [(2, [104, 128, 140, 148, 82, 90]), (2, [128, 103, 140, 148, 90, 81])]),
    (61, 61, [1], [(0, 1)], [(2, [101, 172, 129, 202, 138, 190, 208]), (2, [101, 172, 129, 202,
     138, 190, 208]), (2, [101, 172, 109, 192, 118, 210, 199]), (2, [101, 172, 109, 192, 118, 210,
     199])]),
    (62, 62, [1, 8, 9], [(0, 1), (0, 8), (0, 9), (6, 1), (1, 9)], [(2, [11, 40, 191, 165, 180, 225,
     63]), (2, [11, 40, 166, 56, 180, 64, 171]), (2, [41, 192, 0, 19, 164, 225, 9]), (2, [41, 192,
     0, 19, 164, 171, 9])]),
    (63, 63, [1], [(0, 1), (15, 1), (5, 1), (13, 1), (14, 1), (4, 1)], [(2, [10, 19, 82, 30, 101,
     38, 46, 90]), (2, [10, 19, 85, 28, 103, 46, 37, 90]), (2, [10, 19, 82, 30, 101, 38, 46, 90]),
     (2, [10, 19, 85, 28, 103, 46, 37, 90])]),
    (64, 64, [1, 3], [(0, 1), (0, 3), (11, 1), (6, 3), (18, 1), (18, 3), (11, 3), (6, 1)], [(2,
     [78, 60, 138, 1, 120, 46, 9, 18]), (2, [78, 60, 135, 154, 0, 9, 19, 45]), (2, [78, 60, 1, 121,
     46, 81, 10, 18]), (2, [78, 60, 138, 157, 0, 9, 18, 45]), (2, [78, 60, 135, 12, 91, 20, 0, 45]),
     (2, [78, 60, 9, 91, 20, 109, 0, 45])]),
    (64, 65, [3, 4], [(0, 3), (0, 4), (21, 4), (14, 3), (11, 4), (4, 3), (5, 3), (3, 4)], [(2, [18,
     36, 82, 109, 29, 11, 90, 45]), (2, [18, 36, 120, 45, 0, 84, 10, 27]), (2, [18, 36, 85, 1, 12,
     28, 45, 90]), (2, [9, 81, 5, 18, 36, 27, 45, 90]), (2, [9, 91, 23, 127, 57, 0, 27, 45]), (2,
     [9, 137, 81, 3, 119, 28, 90, 19])]),
    (65, 65, [1], [(0, 1), (3, 1), (11, 1), (4, 1), (13, 1), (5, 1)], [(2, [37, 1, 85, 94, 109,
     119, 27, 54]), (2, [37, 1, 95, 120, 81, 56, 108, 27]), (2, [37, 1, 92, 149, 81, 27, 108, 54]),
     (2, [37, 1, 82, 91, 110, 129, 27, 54])]),
    (66, 66, [1, 9], [(0, 1), (0, 9), (6, 1), (1, 9), (8, 1), (6, 9)], [(6, [1, 60, 164, 183, 46,
     227, 27]), (6, [1, 60, 208, 183, 228, 162, 27]), (6, [23, 60, 209, 229, 1, 11, 171]), (6, [23,
     60, 182, 229, 1, 11, 162])]),
    (67, 67, [1], [(0, 1), (5, 1), (14, 1)], [(2, [20, 83, 122, 48, 100, 110, 90, 126]), (2, [20,
     83, 122, 48, 100, 110, 90, 126]), (2, [20, 83, 122, 48, 100, 110, 90, 126]), (2, [20, 83, 122,
     48, 100, 110, 90, 126]), (2, [20, 86, 129, 48, 108, 92, 99, 117]), (2, [20, 86, 129, 48, 108,
     92, 99, 117]), (2, [20, 86, 129, 48, 108, 92, 99, 117]), (2, [20, 86, 129, 48, 108, 92, 99,
     117])]),
    (68, 68, [1, 4], [(0, 1), (0, 4), (6, 4), (9, 1), (6, 1), (2, 1), (2, 4), (3, 4)], [(2, [1, 10,
     118, 84, 57, 38, 27, 45]), (2, [1, 10, 90, 38, 109, 27, 118, 54, 45]), (2, [1, 10, 148, 158,
     39, 47, 55, 27]), (2, [1, 10, 127, 109, 27, 36, 46, 54]), (2, [31, 40, 99, 81, 1, 9, 19, 54]),
     (2, [31, 40, 90, 100, 12, 56, 0, 18]), (2, [31, 40, 120, 11, 82, 0, 91, 54, 18]), (2, [31, 40,
     148, 158, 11, 19, 54, 0])]),
    (68, 69, [2, 18], [(0, 2), (7, 2), (8, 2), (1, 2), (0, 18), (8, 18), (1, 18), (7, 18)], [(2,
     [1, 46, 99, 117, 83, 18, 55, 10, 36]), (2, [1, 46, 11, 22, 127, 119, 27, 36]), (2, [1, 46, 82,
     145, 11, 37, 20, 27]), (2, [1, 149, 10, 22, 38, 47, 82, 27]), (2, [19, 90, 28, 136, 37, 1, 82,
     9, 45]), (2, [19, 90, 153, 0, 9, 127, 36, 45]), (2, [19, 90, 1, 119, 9, 27, 36, 46]), (2, [19,
     90, 55, 126, 155, 45, 9, 0])]),
    (69, 69, [1], [(0, 1), (5, 1), (14, 1)], [(2, [10, 29, 39, 47, 83, 92, 127, 99]), (2, [10, 96,
     40, 29, 47, 99, 109, 117]), (2, [10, 93, 51, 29, 38, 99, 109, 117]), (2, [10, 29, 39, 47, 83,
     93, 118, 99]), (2, [10, 29, 39, 118, 91, 48, 81, 99]), (2, [10, 29, 39, 47, 91, 119, 99, 81]),
     (2, [10, 29, 39, 47, 145, 92, 81, 99]), (2, [10, 29, 39, 47, 91, 120, 99, 81])]),
    (70, 70, [1], [(0, 1), (42, 1), (17, 1), (20, 1), (4, 1), (5, 1)], [(2, [10, 19, 82, 30, 101,
     38, 46, 90]), (2, [10, 19, 85, 28, 103, 46, 37, 90]), (2, [10, 19, 82, 30, 101, 38, 46, 90]),
     (2, [10, 19, 85, 28, 103, 46, 37, 90])]),
    (71, 71, [1], [(0, 1), (20, 1), (5, 1), (23, 1), (24, 1), (6, 1), (19, 1), (4, 1)], [(2, [1,
     10, 127, 84, 57, 38, 27, 45]), (2, [1, 10, 157, 149, 39, 47, 55, 27]), (2, [1, 10, 39, 81, 109,
     117, 46, 54])]),
    (71, 72, [2], [(0, 2), (4, 2), (14, 2), (15, 2), (32, 2), (3, 2), (11, 2), (28, 2)], [(2, [1,
     46, 108, 27, 83, 9, 19, 36]), (2, [1, 46, 127, 155, 37, 11, 19, 27]), (2, [1, 46, 81, 54, 103,
     18, 36, 9])]),
    (72, 72, [1, 38], [(0, 1), (3, 1), (11, 1), (0, 38), (12, 1), (4, 1), (5, 38), (5, 1), (4,
     38)], [(2, [37, 1, 85, 94, 120, 127, 27, 54]), (2, [37, 1, 95, 120, 81, 56, 108, 27]), (2, [37,
     1, 82, 91, 130, 155, 27, 54]), (2, [37, 1, 92, 149, 81, 27, 108, 54])])]

/-- The integer matrices with the codes in the `l`-th entry of `formTable`. -/
private def forms (l : ℕ) : List IntMat := (formTable[l]?.getD []).map (balancedMat 9)

/-- For `l < 73` and every `f` in `forms l`, `formOnCoboundaries` vanishes for the generators of
entry `l` and `f`. -/
private theorem forms_ok : (List.range 73).all (fun l ↦
    (forms l).all fun f ↦ formOnCoboundaries (generators l) f == 0) = true := by
  decide +kernel

/-- For `l < 73` and every `f` in `forms l`, `formOnCoboundaries` vanishes for the generators of
entry `l` and `f`. -/
private theorem formOnCoboundaries_forms {l : ℕ} (hl : l < 73) {f : IntMat} (hf : f ∈ forms l) :
    formOnCoboundaries (generators l) f = 0 :=
  beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp forms_ok l (List.mem_range.mpr hl)) f hf)

/-- If `l ≤ k < 73` and the entries `l` and `k` of `pointGroupTable` have the same `signature`, then
`comparisonTable` has a member for `l` and `k`, or `l = k` and at most one row refers to this entry.
-/
private theorem comparisonTable_complete : (List.range 73).all (fun k ↦ (List.range (k + 1)).all
    fun l ↦ signature l != signature k || l == k && decide ((rowsOf k).length ≤ 1) ||
      comparisonTable.any fun e ↦ e.1 == l && e.2.1 == k) = true := by
  decide +kernel

/-- The members of `comparisonTable` at the places `i` with `i % 6 = n` pass `pairOK`. -/
private def comparisonsOK (n : ℕ) : Bool :=
  comparisonTable.zipIdx.all fun p ↦ p.2 % 6 != n || pairOK (forms p.1.1) p.1.2.1 p.1.1 p.1.2.2

/-- The check `comparisonsOK n` holds for `n < 3`. -/
private theorem comparisonsOK_of_lt_three (n : ℕ) (hn : n < 3) : comparisonsOK n = true := by
  interval_cases n <;> decide +kernel

/-- The check `comparisonsOK n` holds for `3 ≤ n < 6`. -/
private theorem comparisonsOK_of_lt_six (n : ℕ) (h3 : 3 ≤ n) (hn : n < 6) :
    comparisonsOK n = true := by
  interval_cases n <;> decide +kernel

/-- The check `comparisonsOK n` holds for `n < 6`. -/
private theorem comparisonsOK_of_lt {n : ℕ} (hn : n < 6) : comparisonsOK n = true :=
  (lt_or_ge n 3).elim (comparisonsOK_of_lt_three n) fun h ↦ comparisonsOK_of_lt_six n h hn

/-- If `l ≤ k < 73` and the entries `l` and `k` of `pointGroupTable` have the same `signature`, then
some data pass `pairOK` for these entries and the forms of entry `l`, or `l = k` and at most one row
refers to this entry. -/
private theorem exists_comparison {k l : ℕ} (hk : k < 73) (hle : l ≤ k)
    (h : signature l = signature k) :
    l = k ∧ (rowsOf k).length ≤ 1 ∨ ∃ e, pairOK (forms l) k l e = true := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp comparisonTable_complete k
    (List.mem_range.mpr hk)) l (List.mem_range.mpr (Nat.lt_succ_of_le hle))
  simp only [h, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.any_eq_true] at h1
  refine h1.imp_right ?_
  rintro ⟨⟨l, k, e⟩, hmem, rfl, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  have h2 := List.all_eq_true.mp (comparisonsOK_of_lt (Nat.mod_lt i (by simp : 0 < 6)))
    ((l, k, e), i) (List.mk_mem_zipIdx_iff_getElem?.mpr hi)
  exact ⟨e, by simpa using h2⟩

/-- The statement of `eq_of_isConjugation` for rows `i` and `j` with `groupIndex j ≤ groupIndex i`.
-/
private theorem eq_of_groupIndex_le {i j : ℕ} (hi : i < 230) (hj : j < 230)
    (hle : groupIndex j ≤ groupIndex i) {m : IntMat} {w : ℝ³} (hm : detMat m = 1)
    (h : IsConjugation (rowMatrices i) (rowCocycle i) j m w) : i = j := by
  rcases exists_comparison (groupIndex_lt hi) hle (signature_eq hi hm h) with ⟨he, hl⟩ | ⟨e, he⟩
  · have hi' := mem_rowsOf hi
    have hj' := he ▸ mem_rowsOf hj
    generalize rowsOf (groupIndex i) = L at hi' hj' hl
    match L, hl with
    | [a], _ => rw [List.mem_singleton.mp hi', List.mem_singleton.mp hj']
  · exact eq_of_pairOK hi hj (fun f hf ↦ formOnCoboundaries_forms (groupIndex_lt hj) hf) he hm h

/-- **Different rows are not conjugate by a matrix of determinant $1$.** Let `i` and `j` be rows of
`rowTable`, with `i, j < 230`, let $m$ be an integer matrix of determinant $1$ and $w \in
\mathbb{R}^3$. If $x \mapsto m x + w$ carries the maps of row `i` to those of row `j` up to integer
translations, in the sense of `IsConjugation`, then `i = j`. -/
theorem eq_of_isConjugation {i j : ℕ} (hi : i < 230) (hj : j < 230) {m : IntMat} {w : ℝ³}
    (hm : detMat m = 1) (h : IsConjugation (rowMatrices i) (rowCocycle i) j m w) : i = j := by
  rcases le_total (groupIndex j) (groupIndex i) with hle | hle
  · exact eq_of_groupIndex_le hi hj hle hm h
  · exact (eq_of_groupIndex_le hj hi hle (detMat_adjMat hm) (h.symm hi hm)).symm

end MathlibExt.Geometry.SpaceGroups
