/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.LinkPath
public import MathlibExt.Combinatorics.UniversalCycles.Packing

/-!
# The two opposite links of a tight double cycle

A completion has one free vertex opposite the exterior vertex. Its incident windows use
the same path word after interchanging its two halves. This identifies exactly which
common neighbors the inner reserve must supply in a simultaneous completion.
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private def swapHalf (r : ℕ) (j : Fin (r + (r + 1) - 1)) : Fin (r + (r + 1) - 1) :=
  ⟨if j.val < r then j.val + r else j.val - r, by have hj := j.isLt; split_ifs <;> omega⟩

private theorem half_inv (r : ℕ) (j : Fin (r + (r + 1) - 1)) : swapHalf r (swapHalf r j) = j := by
  apply Fin.ext
  dsimp only [swapHalf]
  split_ifs <;> omega

private def halfPerm (r : ℕ) : Equiv.Perm (Fin (r + (r + 1) - 1)) :=
  ⟨swapHalf r, swapHalf r, half_inv r, half_inv r⟩

private def series {V : Type*} {r : ℕ} (a : Fin (r + (r + 1) - 1) ↪ V) (x y : V)
    (i : Fin (2 * (r + 1))) :=
  if h : i.val < r then a ⟨i.val, by omega⟩ else if hmid : i.val = r then x else
    if h' : i.val < 2 * r + 1 then a ⟨i.val - 1, by omega⟩ else y

private theorem turn {V : Type*} {r : ℕ} (a : Fin (r + (r + 1) - 1) ↪ V) (x y : V)
    (i : Fin (2 * (r + 1))) : let p := 2 * (r + 1)
    series a x y ⟨(i.val + r + 1) % p, Nat.mod_lt _ (by dsimp only [p]; omega)⟩ =
      series ((halfPerm r).toEmbedding.trans a) y x i := by
  have hi := i.isLt
  have hv : (i.val + r + 1) % (2 * (r + 1)) =
      if i.val < r + 1 then i.val + r + 1 else i.val - (r + 1) := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have moved (j : Fin (r + (r + 1) - 1)) : ((halfPerm r).toEmbedding j).val =
      if j.val < r then j.val + r else j.val - r := rfl
  dsimp only
  by_cases h : i.val < r + 1 <;> simp only [h, ↓reduceIte] at hv
  all_goals
    dsimp only [series, Function.Embedding.trans_apply]
    split_ifs <;>
      first
      | rfl
      | omega
      | apply congrArg a; apply Fin.ext; rw [moved]; dsimp only; split_ifs <;> omega

private theorem first_windows {V : Type*} [DecidableEq V] {r : ℕ}
    (a : Fin (r + (r + 1) - 1) ↪ V) (x y : V) (i : Fin (r + 1)) :
    (Finset.univ.image fun j : Fin (r + 1) ↦ series a x y
      ⟨i.val + j.val, by have h := i.isLt; have h' := j.isLt; omega⟩) = insert x
      (Finset.univ.image fun j : Fin r ↦ a ⟨i.val + j.val, by
        have h := i.isLt; have h' := j.isLt; omega⟩) := by
  have hi := i.isLt
  ext z
  constructor
  · intro h
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    have hj := j.isLt
    by_cases hl : i.val + j.val < r
    · have hh : j.val < r := by omega
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨⟨j, hh⟩, Finset.mem_univ _, by simp [series, hl]⟩
    by_cases hm : i.val + j.val = r
    · simp [series, hm]
    · apply Finset.mem_insert_of_mem
      have hj' : j.val - 1 < r := by omega
      exact Finset.mem_image.mpr ⟨⟨j.val - 1, hj'⟩, Finset.mem_univ _, by
        simp only [series, hl, hm, show i.val + j.val < 2 * r + 1 by omega, ↓reduceDIte]
        exact congrArg a (Fin.ext (by dsimp; omega))⟩
  · intro h
    rcases Finset.mem_insert.mp h with rfl | h
    · let j : Fin (r + 1) := ⟨r - i.val, by omega⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by
        simp [series, j, Nat.add_sub_of_le (by omega : i.val ≤ r)]⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
      have hj := j.isLt
      by_cases hl : i.val + j.val < r
      · exact Finset.mem_image.mpr ⟨⟨j, by omega⟩, Finset.mem_univ _, by simp [series, hl]⟩
      · let l : Fin (r + 1) := ⟨j.val + 1, by omega⟩
        refine Finset.mem_image.mpr ⟨l, Finset.mem_univ _, ?_⟩
        have h₁ : ¬i.val + l.val < r := by dsimp [l]; omega
        have h₂ : i.val + l.val ≠ r := by dsimp [l]; omega
        have h₃ : i.val + l.val < 2 * r + 1 := by dsimp [l]; omega
        simp only [series, h₁, h₂, h₃, ↓reduceDIte]
        exact congrArg a (Fin.ext (by simp [l]))

private theorem close_at_positions {V : Type*} [DecidableEq V] {r : ℕ} (hr : 0 < r)
    (a : Fin (r + (r + 1) - 1) ↪ V) (x y : V) (hxy : x ≠ y)
    (hx : ∀ i, a i ≠ x) (hy : ∀ i, a i ≠ y) :
    ∃ (b : Fin (r + (r + 1) - 1) ↪ V) (f : Fin (2 * (r + 1)) ↪ V),
      (∀ j, b j = a ⟨if j.val < r then j.val + r else j.val - r, by
        have hj := j.isLt; split_ifs <;> omega⟩) ∧
      (∀ i, f i = series a x y i) ∧ cycleCopy f = ((pathCopy r (r + 1) a).image (insert x)) ∪
        ((pathCopy r (r + 1) b).image (insert y)) := by
  classical
  let b := (halfPerm r).toEmbedding.trans a
  let p := 2 * (r + 1)
  have hp : 0 < p := by dsimp [p]; omega
  let f : Fin p ↪ V := ⟨series a x y, by
    intro i j he
    have hi := i.isLt
    have hj := j.isLt
    dsimp [p] at hi hj
    dsimp only [series] at he
    split_ifs at he <;>
      first
      | exact False.elim (hx _ he)
      | exact False.elim (hx _ he.symm)
      | exact False.elim (hy _ he)
      | exact False.elim (hy _ he.symm)
      | exact False.elim (hxy he)
      | exact False.elim (hxy he.symm)
      | exact Fin.ext (by have hh := congrArg Fin.val (a.injective he); dsimp at hh; omega)
      | exact Fin.ext (by omega)⟩
  let X (i : Fin p) := Finset.univ.image fun j : Fin (r + 1) ↦
    f ⟨(i.val + j.val) % p, Nat.mod_lt _ hp⟩
  let W (g : Fin (r + (r + 1) - 1) ↪ V) (i : Fin (r + 1)) :=
    Finset.univ.image fun j : Fin r ↦ g ⟨i.val + j.val, by
      have h := i.isLt; have h' := j.isLt; omega⟩
  let i₀ (i : Fin (r + 1)) : Fin p := ⟨i, i.isLt.trans (by dsimp [p]; omega)⟩
  let i₁ (i : Fin (r + 1)) : Fin p := ⟨r + 1 + i.val, by have h := i.isLt; dsimp [p]; omega⟩
  have low (i : Fin (r + 1)) : X (i₀ i) = insert x (W a i) := by
    rw [← first_windows a x y i]
    apply Finset.image_congr
    intro j _
    exact congrArg f (Fin.ext (Nat.mod_eq_of_lt (by
      have h := i.isLt; have h' := j.isLt; dsimp [p, i₀]; omega)))
  have high (i : Fin (r + 1)) : X (i₁ i) = insert y (W b i) := by
    rw [← first_windows b y x i]
    apply Finset.image_congr
    intro j _
    let u : Fin p := ⟨i.val + j.val, by have h := i.isLt; have h' := j.isLt; dsimp [p]; omega⟩
    have h := turn a x y u
    change series a x y ⟨((r + 1 + i.val) + j.val) % p, _⟩ = _
    simpa only [u, p, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  refine ⟨b, f, fun _ ↦ rfl, fun _ ↦ rfl, Finset.ext fun e ↦ ?_⟩
  have mem : e ∈ cycleCopy f ↔ ∃ i, X i = e := by
    simp [X, p, cycleCopy, tightDoubleCycle, Finset.image_image, Function.comp_def]
  rw [mem]
  constructor
  · rintro ⟨i, rfl⟩
    rcases lt_or_ge i.val (r + 1) with h | h
    · let j : Fin (r + 1) := ⟨i, h⟩
      have hh : i = i₀ j := Fin.ext rfl
      rw [hh, low]
      exact Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    · let j : Fin (r + 1) := ⟨i.val - (r + 1), by have hi := i.isLt; dsimp [p] at hi; omega⟩
      have hh : i = i₁ j := Fin.ext (by dsimp [i₁, j]; omega)
      rw [hh, high]
      exact Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  · intro h
    rcases Finset.mem_union.mp h with h | h <;> obtain ⟨e', he, rfl⟩ := Finset.mem_image.mp h <;>
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    · exact ⟨i₀ j, low j⟩
    · exact ⟨i₁ j, high j⟩

/-- **Closing a tight link path at an opposite vertex.** Fix $r>0$. Given a simple tight
$r$-uniform path with $r+1$ edges, write its ordered vertices in two blocks of $r$ vertices.
For two distinct new vertices $x,y$, there is an injective tight $(r+1)$-cycle of length
$2(r+1)$. Its edges are precisely the path edges enlarged by $x$ together with the edges
enlarged by $y$ of the path obtained by interchanging the two vertex blocks. Thus host
constraints at the opposite vertex depend on this second path, not on arbitrary new edges.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight cycles;
opposite-link description)][glockJoosKuhnOsthus2020]. -/
public theorem close_link_path {V : Type*} [DecidableEq V] {r : ℕ} (hr : 0 < r)
    (a : Fin (r + (r + 1) - 1) ↪ V) (x y : V) (hxy : x ≠ y)
    (hx : ∀ i, a i ≠ x) (hy : ∀ i, a i ≠ y) :
    ∃ (b : Fin (r + (r + 1) - 1) ↪ V) (f : Fin (2 * (r + 1)) ↪ V),
      (∀ j, b j = a ⟨if j.val < r then j.val + r else j.val - r, by
        have hj := j.isLt; split_ifs <;> omega⟩) ∧
      cycleCopy f = ((pathCopy r (r + 1) a).image (insert x)) ∪
        ((pathCopy r (r + 1) b).image (insert y)) := by
  obtain ⟨b, f, swap, _, eq⟩ := close_at_positions hr a x y hxy hx hy
  exact ⟨b, f, swap, eq⟩

private theorem read_slots {V : Type*} {r : ℕ} (f : Fin (2 * (r + 1)) ↪ V) :
    let mid : Fin (2 * (r + 1)) := ⟨r, by omega⟩
    let last : Fin (2 * (r + 1)) := ⟨2 * r + 1, by omega⟩
    ∃ a : Fin (r + (r + 1) - 1) ↪ V,
      (∀ j : Fin r, a ⟨j.val, by have h := j.isLt; omega⟩ =
        f ⟨j.val, by have h := j.isLt; omega⟩) ∧
      (∀ j, r ≤ j.val → a j = f ⟨j.val + 1, by have h := j.isLt; omega⟩) ∧
      (∀ j, a j ≠ f mid ∧ a j ≠ f last) ∧ ∀ i, series a (f mid) (f last) i = f i := by
  intro mid last
  let p := 2 * (r + 1)
  let skip : Fin (r + (r + 1) - 1) ↪ Fin p := ⟨fun j ↦
    ⟨if j.val < r then j.val else j.val + 1, by
      have h := j.isLt; dsimp only [p]; split_ifs <;> omega⟩,
    fun i j eq ↦ Fin.ext (by
      have h := congrArg Fin.val eq
      change (if i.val < r then i.val else i.val + 1) =
        (if j.val < r then j.val else j.val + 1) at h
      split_ifs at h <;> omega)⟩
  have skipVal (j) : (skip j).val = if j.val < r then j.val else j.val + 1 := rfl
  let a := skip.trans f
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · intro j; apply congrArg f; apply Fin.ext
    change (if j.val < r then j.val else j.val + 1) = j.val
    rw [ite_eq_left j.isLt]
  · intro j hj; apply congrArg f; apply Fin.ext
    change (if j.val < r then j.val else j.val + 1) = j.val + 1
    rw [ite_eq_right (Nat.not_lt_of_ge hj)]
  · intro j; have hi := j.isLt
    constructor
    · intro eq; have h : (skip j).val = mid.val := congrArg Fin.val (f.injective eq)
      rw [skipVal] at h; change (if j.val < r then j.val else j.val + 1) = r at h
      split_ifs at h <;> omega
    · intro eq; have h : (skip j).val = last.val := congrArg Fin.val (f.injective eq)
      rw [skipVal] at h; change (if j.val < r then j.val else j.val + 1) = 2 * r + 1 at h
      split_ifs at h <;> omega
  · intro i
    dsimp only [series, a, Function.Embedding.trans_apply]
    have hi := i.isLt
    change i.val < 2 * (r + 1) at hi
    split_ifs <;> apply congrArg f <;> apply Fin.ext <;> simp only [skipVal, mid, last] <;>
      first | omega | split_ifs <;> omega

/-- **Reading both actual paths from an already chosen cycle.** For $r>0$ and an
injectively labeled cycle on $2(r+1)$ positions, distinguish the letters in positions
$r$ and $2r+1$, numbering from zero. Removing these letters in order gives a path word;
exchanging its halves gives its opposite. The cycle edges are exactly the two cones on
these respective path families at the distinguished positions. This identity retains
the actual chosen cycle, not merely the existence of some other completion.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight cycles; reading
antipodal links)][glockJoosKuhnOsthus2020]. -/
public theorem read_opposite_paths {V : Type*} [DecidableEq V] {r : ℕ} (hr : 0 < r)
    (f : Fin (2 * (r + 1)) ↪ V) :
    let x := f ⟨r, by omega⟩
    let y := f ⟨2 * r + 1, by omega⟩
    ∃ a b : Fin (r + (r + 1) - 1) ↪ V,
      (∀ j : Fin r, a ⟨j.val, by have h := j.isLt; omega⟩ =
        f ⟨j.val, by have h := j.isLt; omega⟩) ∧
      (∀ j, r ≤ j.val → a j = f ⟨j.val + 1, by have h := j.isLt; omega⟩) ∧
      (∀ j, b j = a ⟨if j.val < r then j.val + r else j.val - r, by
        have h := j.isLt; split_ifs <;> omega⟩) ∧
      cycleCopy f = (pathCopy r (r + 1) a).image (insert x) ∪
        (pathCopy r (r + 1) b).image (insert y) := by
  intro x y
  obtain ⟨a, first, last, avoid, rep⟩ := read_slots f
  have xy : x ≠ y := fun eq ↦ by have h := congrArg Fin.val (f.injective eq); dsimp at h; omega
  obtain ⟨b, g, swap, rep', edges⟩ := close_at_positions hr a x y xy
    (fun j ↦ (avoid j).1) (fun j ↦ (avoid j).2)
  have eq : g = f := Function.Embedding.ext fun i ↦ (rep' i).trans (rep i)
  exact ⟨a, b, first, last, swap, eq ▸ edges⟩

/-- **Opposite word.** Interchange the two $r$-letter halves of an injective word on
$2r$ positions. The empty word is allowed when $r=0$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: links at opposite vertices
of a tight double cycle)][glockJoosKuhnOsthus2020]. -/
@[expose] public def oppositeWord {V : Type*} (r : ℕ) (w : Fin (r + (r + 1) - 1) ↪ V) :
    Fin (r + (r + 1) - 1) ↪ V where
  toFun j := w ⟨if j.val < r then j.val + r else j.val - r, by
    have h := j.isLt; split_ifs <;> omega⟩
  inj' := by
    intro i j eq; have he := congrArg Fin.val (w.injective eq)
    change (if i.val < r then i.val + r else i.val - r) =
      (if j.val < r then j.val + r else j.val - r) at he
    apply Fin.ext; have hi := i.isLt; have hj := j.isLt; split_ifs at he <;> omega

/-- **Evaluating the opposite word.** The first $r$ positions read the second half
and the remaining positions read the first half in their original order.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: links at opposite vertices
of a tight double cycle)][glockJoosKuhnOsthus2020]. -/
public theorem oppositeWord_apply {V : Type*} (r : ℕ) (w : Fin (r + (r + 1) - 1) ↪ V)
    (j : Fin (r + (r + 1) - 1)) : oppositeWord r w j = w ⟨if j.val < r then j.val + r else
      j.val - r, by have h := j.isLt; split_ifs <;> omega⟩ := rfl

end MathlibExt.Combinatorics.UniversalCycles
