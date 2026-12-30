/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.GridLadders
public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.LadderFamily

/-!
# Eliminating the ladders of the grid matrix
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets

open Grid Cslib.Complexity.DenseSAT

variable {R : Type*} [CommRing R]

-- The ladders of the grid: the pairs `((r, s), e)`, $e \in \{0, 1\}$, whose cell $(r, s)$
-- holds a literal.
def gridLadders (φ : CNF) (m V : ℕ) : Finset ((Fin (m + 1) × Fin (V + 1)) × Fin 2) :=
  Finset.univ.filter fun o => (cellSlot φ o.1.1 o.1.2).isSome

theorem gridLv_eq_some (φ : CNF) {m V k : ℕ} {o : (Fin (m + 1) × Fin (V + 1)) × Fin 2}
    {x : Vtx m V k} {p : ℕ × Bool} (h : gridLv φ o x = some p) :
    x.1 = o.1.1 ∧ x.2.1 = o.1.2 ∧ (cellSlot φ o.1.1 o.1.2).isSome ∧
      ∃ (ℓ : Fin 4) (j : Fin k), x.2.2 = .inr (ℓ, j) ∧
        (ℓ : ℕ) = 2 * o.2 + (if p.2 then 1 else 0) ∧ (j : ℕ) = p.1 := by
  obtain ⟨xr, xs, xo⟩ := x
  simp only [gridLv] at h
  split_ifs at h with hc
  refine ⟨hc.1, hc.2.1, hc.2.2, ?_⟩
  rcases xo with i | ⟨ℓ, j⟩
  · simp at h
  · refine ⟨ℓ, j, rfl, ?_⟩
    simp only at h
    split_ifs at h with h1 h2 <;> simp only [Option.some.injEq] at h <;>
      obtain rfl := h <;> simp_all

theorem gridLv_spec (φ : CNF) {m V k : ℕ} (o : (Fin (m + 1) × Fin (V + 1)) × Fin 2)
    (hlit : (cellSlot φ o.1.1 o.1.2).isSome) :
    LadderSpec (gridMat φ m V k : Matrix _ _ R) (gridLv φ o) k (gridLp o) (gridLq o) where
  lt x j c h := by
    obtain ⟨-, -, -, ℓ, j', -, -, hj⟩ := gridLv_eq_some φ h
    simp only at hj
    omega
  ex j c hj := by
    have := o.2.isLt
    refine ⟨(o.1.1, o.1.2, .inr (⟨2 * o.2 + (if c then 1 else 0), by cases c <;> simp <;> omega⟩,
      ⟨j, hj⟩)), ?_⟩
    cases c <;> simp [gridLv, hlit]
  inj x y hxy hx := by
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hx
    obtain ⟨hx1, hx2, -, ℓ, j, hx3, hℓ, hj⟩ := gridLv_eq_some φ hp
    obtain ⟨hy1, hy2, -, ℓ', j', hy3, hℓ', hj'⟩ := gridLv_eq_some φ (hxy ▸ hp)
    obtain ⟨xr, xs, xo⟩ := x
    obtain ⟨yr, ys, yo⟩ := y
    simp only at hx1 hx2 hx3 hy1 hy2 hy3
    subst hx1 hx2 hy1 hy2 hx3 hy3
    have e1 : ℓ = ℓ' := Fin.ext (by omega)
    have e2 : j = j' := Fin.ext (by omega)
    rw [e1, e2]
  hp := by simp [gridLv, gridLp]
  hq := by simp [gridLv, gridLq]
  rowA x j h y := gridMat_ladder_rowA φ o x j h y
  rowB x j h y := gridMat_ladder_rowB φ o x j h y
  col x y j c hx hy := gridMat_ladder_col φ o x y j c hx hy

/-- **The ladders of the grid eliminated.** Over every commutative ring, for every dense CNF
formula $\varphi$ and $m, V, k \in \mathbb{N}$, the permanent of the grid matrix equals the
permanent of the grid matrix with its ladders eliminated: the matrix obtained from it when,
for every cell $(r, s)$ that holds a literal, the vertices of the four ladders of the cell
(the offsets $(\ell, j)$ with $\ell < 4$, $j < k$) are isolated (their rows and columns become
those of the identity matrix) and $2^k - 1$ is added to the entry from fixed vertex $4$ to fixed
vertex $6$ and to the entry from fixed vertex $5$ to fixed vertex $4$ of the cell. -/
theorem pm_gridMat_eq (φ : CNF) (m V k : ℕ) :
    pm (gridMat φ m V k : Matrix _ _ R) =
      pm (ladderFamilyResult (gridMat φ m V k) (gridLv φ) k gridLp gridLq (gridLadders φ m V)) :=
  pm_ladder_family _ _ _ _ _ _
    (fun o ho => gridLv_spec φ o (by simpa [gridLadders] using ho))
    (fun o _ o' _ hoo' x hx => by
      by_contra h
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hx
      obtain ⟨p', hp'⟩ := Option.ne_none_iff_exists'.1 h
      obtain ⟨hx1, hx2, -, ℓ, j, hx3, hℓ, -⟩ := gridLv_eq_some φ hp
      obtain ⟨hy1, hy2, -, ℓ', j', hy3, hℓ', -⟩ := gridLv_eq_some φ hp'
      rw [hx3] at hy3
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hy3
      obtain ⟨rfl, -⟩ := hy3
      apply hoo'
      have h2 : o.2 = o'.2 := by
        have := o.2.isLt
        have := o'.2.isLt
        apply Fin.ext
        split_ifs at hℓ hℓ' <;> omega
      obtain ⟨⟨a, b⟩, c⟩ := o
      obtain ⟨⟨a', b'⟩, c'⟩ := o'
      simp only at hx1 hx2 hy1 hy2 h2
      rw [← hx1, ← hx2, hy1, hy2, h2])
    (fun o _ o' _ => by constructor <;> (unfold gridLv; split_ifs <;> rfl))
    (fun o _ o' _ hp hq => by
      obtain ⟨⟨a, b⟩, c⟩ := o
      obtain ⟨⟨a', b'⟩, c'⟩ := o'
      simp only [gridLp, Prod.mk.injEq, Sum.inl.injEq] at hp
      obtain ⟨rfl, rfl, hc⟩ := hp
      fin_cases c <;> fin_cases c' <;> simp_all)

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets
