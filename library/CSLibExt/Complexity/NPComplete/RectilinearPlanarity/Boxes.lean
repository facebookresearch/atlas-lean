/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.PortGrid
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Mesh

/-!
# Three rectangles on a link

A decorated link uses eight private vertices. In the central cycle
`0,1,2,3`, the first lead meets vertex 0. A second rectangle shares
the side from 0 to 3. The third shares either 3 to 2, giving one
bend and the exit at 2, or 1 to 2, giving two bends and the exit at 1.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

/-- A primary mesh vertex or one of eight private labels on a link. -/
abbrev Label := (ℕ × ℕ) ⊕ (Link × Fin 8)

/-- The primary label of an index vertex. -/
def baseLabel (v : ℕ × ℕ) : Label := .inl v

/-- The private label at a local address. -/
def post (e : Link) (i : Fin 8) : Label := .inr (e,i)

/-- Edges for a link of weight zero, one, or at least two, using a
plain segment, an L of three rectangles, or three rectangles in a row. -/
def pieces (e : Link) (k : ℕ) : List (Label × Label) :=
  let u := baseLabel e.1
  let v := baseLabel (tip e)
  let a := post e
  if k = 0 then [(u, v)] else
    [(u, a 0), (a 0, a 1), (a 0, a 3), (a 1, a 2), (a 3, a 2),
      (a 0, a 4), (a 4, a 5), (a 3, a 5)] ++
      if k = 1 then [(a 2, a 6), (a 6, a 7), (a 3, a 7), (a 2, v)]
      else [(a 1, a 6), (a 6, a 7), (a 2, a 7), (a 1, v)]

/-- Permitted marks inside a link path. Besides the direct edge,
allow a private vertex paired with a primary vertex or with any
private vertex of this link, including itself. -/
inductive LinkMark (e : Link) : Sym2 Label → Prop
  | direct : LinkMark e s(baseLabel e.1, baseLabel (tip e))
  | lead (u : ℕ × ℕ) (i : Fin 8) : LinkMark e s(baseLabel u, post e i)
  | localPair (i j : Fin 8) : LinkMark e s(post e i, post e j)

namespace LinkMark

variable {e d : Link} {z : Sym2 Label}

/-- The positive links have distinct endpoints. -/
theorem tip_ne (e : Link) : tip e ≠ e.1 := by
  rcases e with ⟨⟨x,y⟩, _ | _⟩ <;> simp [tip]

/-- The unordered pair of endpoints determines a positive link. -/
theorem endpoints {e d : Link}
    (h : s(baseLabel e.1, baseLabel (tip e)) = s(baseLabel d.1, baseLabel (tip d))) :
    e = d := by
  rcases e with ⟨⟨x,y⟩, _ | _⟩ <;> rcases d with ⟨⟨a,b⟩, _ | _⟩ <;>
    rw [Sym2.eq_iff] at h <;> simp [baseLabel, tip] at h ⊢ <;> omega

/-- A primary vertex mark cannot be a link interior mark. -/
theorem clear (e : Link) (v : ℕ × ℕ) : ¬LinkMark e s(baseLabel v, baseLabel v) := by
  intro h
  generalize he : s(baseLabel v, baseLabel v) = z at h
  cases h <;> rw [Sym2.eq_iff] at he <;> simp [baseLabel, post] at he
  exact tip_ne e (by grind)

/-- Any permitted interior mark determines the link. -/
theorem unique (h : LinkMark e z) (g : LinkMark d z) : e = d := by
  generalize he : z = t at g
  cases h <;> cases g
  · exact endpoints he
  all_goals rw [Sym2.eq_iff] at he; simp [post, baseLabel] at he
  all_goals grind

end LinkMark

namespace Plot

/-- Widen a marked path's allowed interior marks. -/
theorem Path.mono {α : Type*} {p : Plot α} {a b : α} {i j : Fin 4} {t : ℤ}
    {S T : Set (Sym2 α)} (h : p.Path a b i j t S) (ht : S ⊆ T) : p.Path a b i j t T :=
  ⟨h.src, h.dst, h.pos.mono (Set.preimage_mono ht), h.neg.mono (Set.preimage_mono ht)⟩

end Plot

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
