/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueWidth.Internal.Chains

/-!
# From expressions to chains

Internal module for the reduction from SAT to CLIQUE-WIDTH. `hasChain_of_generated`: when the
tripled graph of two cliques, each with at least two vertices, is the value of a `k`-expression,
the two cliques have a chain of width `k`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CliqueWidth.Internal

open Finset SimpleGraph Relation

/-! ### Parts of an expression for a given graph -/

section Fits

variable {U W W₁ W₂ : Type} {T : SimpleGraph U} {k : ℕ} {f : W → U} {H : SimpleGraph W}
  {l : W → Fin k} {j : W₁ → W₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}

-- The labelled graph `(H, l)`, placed in `T` by `f`, can still grow into `T`: a vertex with the
-- same label as an end of a missing edge is adjacent in `T` to the other end.
private structure Fits (T : SimpleGraph U) (f : W → U) (H : SimpleGraph W) (l : W → Fin k) :
    Prop where
  inj : Function.Injective f
  hom : ∀ x y, H.Adj x y → T.Adj (f x) (f y)
  twin : ∀ x y w, l x = l y → T.Adj (f x) w → (∀ z, f z = w → ¬ H.Adj x z) → T.Adj (f y) w

-- `H₁` is a union of components of `H₂`.
private structure Part (j : W₁ → W₂) (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) : Prop where
  inj : Function.Injective j
  adj : ∀ x w, H₂.Adj (j x) w ↔ ∃ y, j y = w ∧ H₁.Adj x y

private theorem part_inl : Part Sum.inl H₁ (H₁ ⊕g H₂) :=
  ⟨Sum.inl_injective, by rintro x (w | w) <;> simp⟩

private theorem part_inr : Part Sum.inr H₂ (H₁ ⊕g H₂) :=
  ⟨Sum.inr_injective, by rintro x (w | w) <;> simp⟩

private theorem Fits.part {f : W₂ → U} {l : W₂ → Fin k} (h : Fits T f H₂ l) (p : Part j H₁ H₂) :
    Fits T (f ∘ j) H₁ (l ∘ j) where
  inj := h.inj.comp p.inj
  hom x y e := h.hom _ _ ((p.adj x _).mpr ⟨y, rfl, e⟩)
  twin x y w e a n := h.twin (j x) (j y) w e a fun z hz e' => by
    obtain ⟨y', rfl, a'⟩ := (p.adj x z).mp e'
    exact n y' hz a'

private theorem Fits.of_join {i j : Fin k} (hij : i ≠ j)
    (h : Fits T f (H ⊔ fromRel fun u v => l u = i ∧ l v = j) l) : Fits T f H l where
  inj := h.inj
  hom x y e := h.hom x y (Or.inl e)
  twin x y w e a n := by
    by_cases c : ∀ z, f z = w → ¬ (H ⊔ fromRel fun u v => l u = i ∧ l v = j).Adj x z
    · exact h.twin x y w e a c
    push Not at c
    obtain ⟨z, rfl, hz⟩ := c
    rcases hz with hz | ⟨_, hz | hz⟩
    · exact (n z rfl hz).elim
    · refine h.hom y z (Or.inr ⟨?_, Or.inl ⟨e ▸ hz.1, hz.2⟩⟩)
      rintro rfl
      exact hij (hz.1.symm.trans (e.trans hz.2))
    · refine h.hom y z (Or.inr ⟨?_, Or.inr ⟨hz.1, e ▸ hz.2⟩⟩)
      rintro rfl
      exact hij (hz.1.symm.trans (e.symm.trans hz.2))

private theorem Fits.of_relabel {i j : Fin k}
    (h : Fits T f H fun v => if l v = i then j else l v) : Fits T f H l where
  inj := h.inj
  hom := h.hom
  twin x y w e := h.twin x y w (by simp [e])

end Fits

/-! ### Vertices met and vertices done -/

section Stages

variable {V W W₁ W₂ : Type} {G : SimpleGraph V} {k : ℕ} {f : W → V ⊕ V × V × Fin 3}
  {H : SimpleGraph W} {l : W → Fin k} {u v : V}

-- An edge between `a` and `b` is present.
private def Drawn (f : W → V ⊕ V × V × Fin 3) (H : SimpleGraph W) (a b : V ⊕ V × V × Fin 3) :
    Prop := ∃ x y, f x = a ∧ f y = b ∧ H.Adj x y

-- The path number `i` from `u` towards `v` is drawn up to the leaf of `v`.
private def Path (f : W → V ⊕ V × V × Fin 3) (H : SimpleGraph W) (u v : V) (i : Fin 3) : Prop :=
  Drawn f H (.inl u) (.inr (u, v, i)) ∧ Drawn f H (.inr (u, v, i)) (.inr (v, u, i))

-- The center `u` is present, and two paths are drawn towards each neighbour of `u`.
private def Done (G : SimpleGraph V) (f : W → V ⊕ V × V × Fin 3) (H : SimpleGraph W) (u : V) :
    Prop :=
  (∃ x, f x = .inl u) ∧ ∀ v, G.Adj u v → ∃ i j, i ≠ j ∧ Path f H u v i ∧ Path f H u v j

-- The center `u` is present, or two leaves of `u` towards one of its neighbours are.
private def Met (G : SimpleGraph V) (f : W → V ⊕ V × V × Fin 3) (u : V) : Prop :=
  (∃ x, f x = .inl u) ∨ ∃ v, G.Adj u v ∧
    ∃ i j, i ≠ j ∧ (∃ x, f x = .inr (u, v, i)) ∧ ∃ x, f x = .inr (u, v, j)

private theorem Done.met_of_adj (h : Done G f H u) (a : G.Adj u v) : Met G f v := by
  obtain ⟨i, j, hij, ⟨_, x, y, _, hy, _⟩, _, x', y', _, hy', _⟩ := h.2 v a
  exact .inr ⟨u, a.symm, i, j, hij, ⟨y, hy⟩, y', hy'⟩

private theorem Done.mono {H' : SimpleGraph W} (hle : H ≤ H') (h : Done G f H u) :
    Done G f H' u := by
  have d {a b} : Drawn f H a b → Drawn f H' a b := fun ⟨x, y, hx, hy, e⟩ => ⟨x, y, hx, hy, hle e⟩
  refine ⟨h.1, fun v a => ?_⟩
  obtain ⟨i, j, hij, hi, hj⟩ := h.2 v a
  exact ⟨i, j, hij, ⟨d hi.1, d hi.2⟩, d hj.1, d hj.2⟩

private theorem not_done_bot (a : G.Adj u v) : ¬ Done G f ⊥ u := fun h => by
  obtain ⟨_, _, _, ⟨⟨_, _, _, _, e⟩, _⟩, _⟩ := h.2 v a
  exact e

section Part

variable {j : W₁ → W₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {f : W₂ → V ⊕ V × V × Fin 3}

private theorem Met.of_part (h : Met G (f ∘ j) u) : Met G f u := by
  obtain ⟨x, hx⟩ | ⟨v, a, i, i', hi, ⟨x, hx⟩, y, hy⟩ := h
  · exact .inl ⟨_, hx⟩
  · exact .inr ⟨v, a, i, i', hi, ⟨_, hx⟩, _, hy⟩

private theorem Done.of_part (p : Part j H₁ H₂) (h : Done G (f ∘ j) H₁ u) : Done G f H₂ u := by
  have d {a b} : Drawn (f ∘ j) H₁ a b → Drawn f H₂ a b := fun ⟨x, y, hx, hy, e⟩ =>
    ⟨_, _, hx, hy, (p.adj x _).mpr ⟨y, rfl, e⟩⟩
  obtain ⟨⟨x, hx⟩, h⟩ := h
  refine ⟨⟨_, hx⟩, fun v a => ?_⟩
  obtain ⟨i, i', hi, q, q'⟩ := h v a
  exact ⟨i, i', hi, ⟨d q.1, d q.2⟩, d q'.1, d q'.2⟩

private theorem Done.part (hf : Function.Injective f) (p : Part j H₁ H₂) (h : Done G f H₂ u)
    (hu : ∃ x, f (j x) = .inl u) : Done G (f ∘ j) H₁ u := by
  have d {a b} (h : Drawn f H₂ a b) (ha : ∃ x, f (j x) = a) : Drawn (f ∘ j) H₁ a b := by
    obtain ⟨x, y, hx, hy, e⟩ := h
    obtain ⟨x', hx'⟩ := ha
    obtain rfl : x = j x' := hf (hx.trans hx'.symm)
    obtain ⟨y', rfl, e'⟩ := (p.adj x' y).mp e
    exact ⟨x', y', hx', hy, e'⟩
  refine ⟨hu, fun v a => ?_⟩
  obtain ⟨i, i', hi, q, q'⟩ := h.2 v a
  have both {i} (q : Path f H₂ u v i) : Path (f ∘ j) H₁ u v i := by
    have q₁ := d q.1 hu
    obtain ⟨_, y, _, hy, _⟩ := id q₁
    exact ⟨q₁, d q.2 ⟨y, hy⟩⟩
  exact ⟨i, i', hi, both q, both q'⟩

end Part

-- Among three paths, two sets of two paths have a common member.
private theorem three_paths {i j i' j' : Fin 3} (h : i ≠ j) (h' : i' ≠ j') :
    i = i' ∨ i = j' ∨ j = i' ∨ j = j' := by
  revert i j i' j'
  decide

private theorem Done.not_met {f : W₁ → V ⊕ V × V × Fin 3} {g : W₂ → V ⊕ V × V × Fin 3}
    (hfg : ∀ x y, f x ≠ g y) {H : SimpleGraph W₁} (h : Done G f H u) : ¬ Met G g u := by
  rintro (⟨y, hy⟩ | ⟨v, a, i', j', hij', ⟨y, hy⟩, z, hz⟩)
  · obtain ⟨x, hx⟩ := h.1
    exact hfg x y (hx.trans hy.symm)
  · obtain ⟨i, j, hij, ⟨⟨_, x, _, hx, _⟩, _⟩, ⟨_, x', _, hx', _⟩, _⟩ := h.2 v a
    rcases three_paths hij hij' with rfl | rfl | rfl | rfl
    · exact hfg x y (hx.trans hy.symm)
    · exact hfg x z (hx.trans hz.symm)
    · exact hfg x' y (hx'.trans hy.symm)
    · exact hfg x' z (hx'.trans hz.symm)

private theorem two_missing {P : Fin 3 → Prop} (h : ¬ ∃ i j, i ≠ j ∧ P i ∧ P j) :
    ∃ i j, i ≠ j ∧ ¬ P i ∧ ¬ P j := by
  by_contra! hn
  by_cases h₀ : P 0
  · by_cases h₁ : P 1
    · exact h ⟨0, 1, by decide, h₀, h₁⟩
    · exact h ⟨0, 2, by decide, h₀, hn 1 2 (by decide) h₁⟩
  · exact h ⟨1, 2, by decide, hn 0 1 (by decide) h₀, hn 0 2 (by decide) h₀⟩

-- An edge of the tripled graph at the image of `x` is still missing.
private def Pending (G : SimpleGraph V) (f : W → V ⊕ V × V × Fin 3) (H : SimpleGraph W) (x : W) :
    Prop := ∃ w, (triple G).Adj (f x) w ∧ ∀ z, f z = w → ¬ H.Adj x z

-- A vertex that is met but not done has a pending center, or a pending leaf whose label is not
-- that of a pending center.
private theorem exists_pending (h : Fits (triple G) f H l) (hm : Met G f u)
    (hd : ¬ Done G f H u) : ∃ x, Pending G f H x ∧ (f x = .inl u ∨ (∃ v i, f x = .inr (u, v, i)) ∧
      ∀ y c, Pending G f H y → f y = .inl c → l x ≠ l y) := by
  by_cases hc : ∃ x, f x = .inl u
  · obtain ⟨x, hx⟩ := hc
    by_cases hp : Pending G f H x
    · exact ⟨x, hp, .inl hx⟩
    have all (w) (a : (triple G).Adj (f x) w) : ∃ z, f z = w ∧ H.Adj x z := by
      by_contra! hn
      exact hp ⟨w, a, hn⟩
    obtain ⟨v, a, hv⟩ : ∃ v, G.Adj u v ∧ ¬ ∃ i j, i ≠ j ∧ Path f H u v i ∧ Path f H u v j := by
      by_contra! hn
      exact hd ⟨⟨x, hx⟩, fun v a => by simpa using hn v a⟩
    have leaf {i} (hi : ¬ Path f H u v i) : ∃ z, f z = .inr (u, v, i) ∧
        (triple G).Adj (f z) (.inr (v, u, i)) ∧ ∀ y, f y = .inr (v, u, i) → ¬ H.Adj z y := by
      obtain ⟨z, hz, e⟩ := all (.inr (u, v, i)) (by rw [hx]; rfl)
      exact ⟨z, hz, by rw [hz]; exact ⟨rfl, a⟩,
        fun y hy e' => hi ⟨⟨x, z, hx, hz, e⟩, z, y, hz, hy, e'⟩⟩
    obtain ⟨i, j, hij, hi, hj⟩ := two_missing hv
    obtain ⟨z, hz, az, nz⟩ := leaf hi
    obtain ⟨z', hz', az', nz'⟩ := leaf hj
    by_cases c₁ : ∀ y c, Pending G f H y → f y = .inl c → l z ≠ l y
    · exact ⟨z, ⟨_, az, nz⟩, .inr ⟨⟨v, i, hz⟩, c₁⟩⟩
    refine ⟨z', ⟨_, az', nz'⟩, .inr ⟨⟨v, j, hz'⟩, fun y c _ hy e => ?_⟩⟩
    push Not at c₁
    obtain ⟨y', c', _, hy', e'⟩ := c₁
    have h₁ := h.twin z' y _ e az' nz'
    have h₂ := h.twin z y' _ e' az nz
    rw [hy] at h₁
    rw [hy'] at h₂
    have hyy : y = y' := h.inj (by rw [hy, hy', ← show v = c from h₁, ← show v = c' from h₂])
    have h₃ := h.twin z z' _ (e'.trans ((congrArg l hyy).symm.trans e.symm)) az nz
    rw [hz'] at h₃
    have h₄ := h₃.1
    simp only [Prod.mk.injEq] at h₄
    exact hij h₄.2.2
  · obtain hx | ⟨v, _, i, _, _, ⟨z, hz⟩, _⟩ := hm
    · exact (hc hx).elim
    have az : (triple G).Adj (f z) (.inl u) := by rw [hz]; rfl
    have nz : ∀ y, f y = .inl u → ¬ H.Adj z y := fun y hy => (hc ⟨y, hy⟩).elim
    refine ⟨z, ⟨_, az, nz⟩, .inr ⟨⟨v, i, hz⟩, fun y c _ hy e => ?_⟩⟩
    have := h.twin z y _ e az nz
    rw [hy] at this
    exact this

-- The vertices that are met but not done are at most as many as the labels.
private theorem active_card (h : Fits (triple G) f H l) (S : Finset V)
    (hS : ∀ u ∈ S, Met G f u ∧ ¬ Done G f H u) : S.card ≤ k := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u₀, h₀⟩
  · simp
  have rep (u : V) (hu : u ∈ S) := exists_pending h (hS u hu).1 (hS u hu).2
  have : Nonempty W := ⟨(rep u₀ h₀).choose⟩
  choose! x hP hx using rep
  have hinj : Set.InjOn (fun u => l (x u)) S := by
    intro u hu u' hu' (e : l (x u) = l (x u'))
    obtain ⟨w, a, n⟩ := hP u hu
    have t := h.twin _ _ w e a n
    rcases hx u hu with hc | ⟨⟨v, i, hp⟩, hne⟩ <;>
      rcases hx u' hu' with hc' | ⟨⟨v', i', hp'⟩, hne'⟩
    · rw [hc] at a
      rw [hc'] at t
      rcases w with w | w
      · exact a.elim
      · exact (show w.1 = u from a).symm.trans t
    · exact (hne' _ u (hP u hu) hc e.symm).elim
    · exact (hne _ u' (hP u' hu') hc' e).elim
    · rw [hp] at a
      rw [hp'] at t
      rcases w with w | w
      · exact (show u = w from a).trans (show u' = w from t).symm
      · have h₁ := a.1.symm.trans t.1
        simp only [Prod.mk.injEq] at h₁
        exact h₁.2.1
  simpa using card_le_card_of_injOn (fun u => l (x u)) (t := univ) (by simp) hinj

end Stages

/-! ### Chains from the stages of an expression -/

section Chain

variable {A B : Type} {r : A → B → Prop} {k : ℕ}

-- The vertices met (`M`) and done (`D`) at one stage of an expression: a vertex that is done has
-- been met, and so have its neighbours.
private structure Stage (r : A → B → Prop) (M D : A ⊕ B → Prop) : Prop where
  met : ∀ u, D u → M u
  adj : ∀ u v, D u → (twoCliques r).Adj u v → M v

open Classical in
-- The vertices of `B` with the property `M`.
private noncomputable def inB [Fintype B] (M : A ⊕ B → Prop) : Finset B :=
  univ.filter fun b => M (.inr b)

private theorem mem_inB [Fintype B] {M : A ⊕ B → Prop} {b : B} : b ∈ inB M ↔ M (.inr b) := by
  simp [inB]

-- The part of a chain read off one stage: up to the vertices of `B` met if only vertices of `A` are
-- done, from the vertices of `B` not done if only vertices of `B` are done, and all of it if both
-- cliques have a vertex that is done.
private structure Chained [Fintype A] [Fintype B] (r : A → B → Prop) (k : ℕ)
    (M D : A ⊕ B → Prop) : Prop where
  left : (∃ a, D (.inl a)) → (∀ b, ¬ D (.inr b)) → ReflTransGen (Step r k) ∅ (inB M)
  right : (∃ b, D (.inr b)) → (∀ a, ¬ D (.inl a)) →
    ReflTransGen (Step r k) (inB fun u => ¬ D u) univ
  both : (∃ a, D (.inl a)) → (∃ b, D (.inr b)) → HasChain r k

-- A step whose vertices are all met but not done.
private theorem step_of_active [Fintype A] {M D : A ⊕ B → Prop}
    (hk : ∀ S : Finset (A ⊕ B), (∀ u ∈ S, M u ∧ ¬ D u) → S.card ≤ k) {S S' : Finset B}
    (hS : S ⊆ S') (hA : ∀ a b, b ∉ S → r a b → M (.inl a) ∧ ¬ D (.inl a))
    (hB : ∀ b ∈ S', M (.inr b) ∧ ¬ D (.inr b)) : Step r k S S' := by
  refine ⟨hS, ?_⟩
  rw [← card_disjSum]
  apply hk
  rintro (a | b) h
  · obtain ⟨b, hb, hr⟩ := mem_outer.mp (inl_mem_disjSum.mp h)
    exact hA a b hb hr
  · exact hB b (inr_mem_disjSum.mp h)

private theorem Stage.met_left {M D : A ⊕ B → Prop} (h : Stage r M D) (hD : ∃ a, D (.inl a))
    (a : A) : M (.inl a) := by
  obtain ⟨a', ha'⟩ := hD
  by_cases e : a' = a
  · exact e ▸ h.met _ ha'
  · exact h.adj _ (.inl a) ha' e

private theorem Stage.met_right {M D : A ⊕ B → Prop} (h : Stage r M D) (hD : ∃ b, D (.inr b))
    (b : B) : M (.inr b) := by
  obtain ⟨b', hb'⟩ := hD
  by_cases e : b' = b
  · exact e ▸ h.met _ hb'
  · exact h.adj _ (.inr b) hb' e

variable [Fintype A] [Fintype B] {M D : A ⊕ B → Prop}

-- After new edges, more vertices are done but no more are met.
private theorem Chained.of_join {D' : A ⊕ B → Prop}
    (hk : ∀ S : Finset (A ⊕ B), (∀ u ∈ S, M u ∧ ¬ D u) → S.card ≤ k)
    (h' : Stage r M D') (hD : ∀ u, D u → D' u) (hc : Chained r k M D) : Chained r k M D' := by
  have last (hA : ∀ a, ¬ D (.inl a)) :
      ReflTransGen (Step r k) (inB fun u => ¬ D u) univ := by
    by_cases h : ∃ b, D (.inr b)
    · exact hc.right h hA
    · push Not at h
      rw [show inB (A := A) (fun u => ¬ D u) = univ from
        eq_univ_of_forall fun b => mem_inB.mpr (h b)]
  refine ⟨fun hA hB => ?_, fun hB hA => ?_, fun hA hB => ?_⟩
  · by_cases h : ∃ a, D (.inl a)
    · exact hc.left h fun b hb => hB b (hD _ hb)
    · push Not at h
      exact .single (step_of_active hk (empty_subset _) (fun a _ _ _ => ⟨h'.met_left hA a, h a⟩)
        fun b hb => ⟨mem_inB.mp hb, fun hb => hB b (hD _ hb)⟩)
  · have hA' (a) : ¬ D (.inl a) := fun h => hA a (hD _ h)
    refine .head (step_of_active hk ?_ ?_ ?_) (last hA')
    · exact fun b hb => mem_inB.mpr fun h => mem_inB.mp hb (hD _ h)
    · intro a b hb hr
      rw [mem_inB, not_not] at hb
      exact ⟨h'.adj _ (.inl a) hb hr, hA' a⟩
    · exact fun b hb => ⟨h'.met_right hB b, mem_inB.mp hb⟩
  · by_cases h : ∃ a, D (.inl a)
    · by_cases g : ∃ b, D (.inr b)
      · exact hc.both h g
      · push Not at g
        have := hc.left h g
        rwa [show inB M = univ from
          eq_univ_of_forall fun b => mem_inB.mpr (h'.met_right hB b)] at this
    · push Not at h
      exact .head (step_of_active hk (empty_subset _) (fun a _ _ _ => ⟨h'.met_left hA a, h a⟩)
        fun b hb => ⟨h'.met_right hB b, mem_inB.mp hb⟩) (last h)

variable {M₁ D₁ M₂ D₂ : A ⊕ B → Prop}

-- The chain at a disjoint union whose first part has finished a vertex of `A`.
private theorem Chained.of_half
    (hk : ∀ S : Finset (A ⊕ B), (∀ u ∈ S, M u ∧ ¬ D u) → S.card ≤ k)
    (h₁ : Stage r M₁ D₁) (h₂ : Stage r M₂ D₂) (hD : ∀ u, D u ↔ D₁ u ∨ D₂ u)
    (m₁ : ∀ u, M₁ u → M u) (m₂ : ∀ u, M₂ u → M u) (n₂ : ∀ u, D₂ u → ¬ M₁ u)
    (c₁ : Chained r k M₁ D₁) (c₂ : Chained r k M₂ D₂) (hA : ∃ a, D₁ (.inl a)) :
    ((∀ b, ¬ D (.inr b)) → ReflTransGen (Step r k) ∅ (inB M)) ∧
      ((∃ b, D (.inr b)) → HasChain r k) := by
  have hA₂ (a) : ¬ D₂ (.inl a) := fun h => n₂ _ h (h₁.met_left hA a)
  have first {S' : Finset B} (hB : ∀ b, ¬ D₁ (.inr b)) (hS : inB M₁ ⊆ S')
      (hS' : ∀ b ∈ S', M (.inr b) ∧ ¬ D (.inr b)) : ReflTransGen (Step r k) ∅ S' := by
    refine (c₁.left hA hB).tail (step_of_active hk hS (fun a b hb hr => ?_) hS')
    refine ⟨m₁ _ (h₁.met_left hA a), fun h => ?_⟩
    rcases (hD _).mp h with h | h
    · exact hb (mem_inB.mpr (h₁.adj _ (.inr b) h hr))
    · exact hA₂ a h
  refine ⟨fun hB => ?_, fun hB => ?_⟩
  · refine first (fun b h => hB b ((hD _).mpr (.inl h))) (fun b hb => ?_) fun b hb => ?_
    · exact mem_inB.mpr (m₁ _ (mem_inB.mp hb))
    · exact ⟨mem_inB.mp hb, hB b⟩
  · by_cases g : ∃ b, D₁ (.inr b)
    · exact c₁.both hA g
    have g₂ : ∃ b, D₂ (.inr b) := by
      obtain ⟨b, hb⟩ := hB
      exact ⟨b, ((hD _).mp hb).resolve_left fun h => g ⟨b, h⟩⟩
    push Not at g
    refine (first (S' := inB fun u => ¬ D₂ u) g (fun b hb => ?_) fun b hb => ?_).trans
      (c₂.right g₂ hA₂)
    · exact mem_inB.mpr fun h => n₂ _ h (mem_inB.mp hb)
    · exact ⟨m₂ _ (h₂.met_right g₂ b), fun h => ((hD _).mp h).elim (g b) (mem_inB.mp hb)⟩

private theorem Chained.of_union
    (hk : ∀ S : Finset (A ⊕ B), (∀ u ∈ S, M u ∧ ¬ D u) → S.card ≤ k)
    (h₁ : Stage r M₁ D₁) (h₂ : Stage r M₂ D₂) (hD : ∀ u, D u ↔ D₁ u ∨ D₂ u)
    (m₁ : ∀ u, M₁ u → M u) (m₂ : ∀ u, M₂ u → M u) (n₁ : ∀ u, D₁ u → ¬ M₂ u)
    (n₂ : ∀ u, D₂ u → ¬ M₁ u) (c₁ : Chained r k M₁ D₁) (c₂ : Chained r k M₂ D₂) :
    Chained r k M D := by
  have half := Chained.of_half hk h₁ h₂ hD m₁ m₂ n₂ c₁ c₂
  have half' := Chained.of_half hk h₂ h₁ (fun u => (hD u).trans or_comm) m₂ m₁ n₁ c₂ c₁
  have split (hA : ∃ a, D (.inl a)) : (∃ a, D₁ (.inl a)) ∨ ∃ a, D₂ (.inl a) := by
    obtain ⟨a, ha⟩ := hA
    exact ((hD _).mp ha).imp (fun h => ⟨a, h⟩) fun h => ⟨a, h⟩
  refine ⟨fun hA hB => ?_, fun hB hA => ?_, fun hA hB => ?_⟩
  · rcases split hA with h | h
    · exact (half h).1 hB
    · exact (half' h).1 hB
  · obtain ⟨b, hb⟩ := hB
    rcases (hD _).mp hb with h | h
    · rw [show inB (A := A) (fun u => ¬ D u) = inB fun u => ¬ D₁ u by
        ext b
        rw [mem_inB, mem_inB, hD, not_or, and_iff_left]
        exact fun h' => n₂ _ h' (h₁.met_right ⟨_, h⟩ b)]
      exact c₁.right ⟨b, h⟩ fun a ha => hA a ((hD _).mpr (.inl ha))
    · rw [show inB (A := A) (fun u => ¬ D u) = inB fun u => ¬ D₂ u by
        ext b
        rw [mem_inB, mem_inB, hD, not_or, and_iff_right]
        exact fun h' => n₁ _ h' (h₂.met_right ⟨_, h⟩ b)]
      exact c₂.right ⟨b, h⟩ fun a ha => hA a ((hD _).mpr (.inr ha))
  · rcases split hA with h | h
    · exact (half h).2 hB
    · exact (half' h).2 hB

variable [Nontrivial A] [Nontrivial B]

private theorem chained_of_generated {W : Type} {H : SimpleGraph W} {l : W → Fin k}
    (h : Generated k W H l) (f : W → (A ⊕ B) ⊕ (A ⊕ B) × (A ⊕ B) × Fin 3)
    (hf : Fits (triple (twoCliques r)) f H l) :
    Chained r k (Met (twoCliques r) f) (Done (twoCliques r) f H) := by
  have stage {W : Type} (H : SimpleGraph W) (f : W → (A ⊕ B) ⊕ (A ⊕ B) × (A ⊕ B) × Fin 3) :
      Stage r (Met (twoCliques r) f) (Done (twoCliques r) f H) :=
    ⟨fun _ h => .inl h.1, fun _ _ h a => h.met_of_adj a⟩
  induction h with
  | vertex i =>
    have none (u) : ¬ Done (twoCliques r) f ⊥ u := by
      rcases u with a | b
      · obtain ⟨a', h⟩ := exists_ne a
        exact not_done_bot (v := .inl a') h.symm
      · obtain ⟨b', h⟩ := exists_ne b
        exact not_done_bot (v := .inr b') h.symm
    exact ⟨fun ⟨a, h⟩ => (none _ h).elim, fun ⟨b, h⟩ => (none _ h).elim,
      fun ⟨a, h⟩ => (none _ h).elim⟩
  | @union V₁ V₂ G₁ G₂ l₁ l₂ _ _ ih₁ ih₂ =>
    have ne (x y) : f (.inl x) ≠ f (.inr y) := fun e => by simpa using hf.inj e
    refine Chained.of_union (active_card hf) (stage G₁ (f ∘ Sum.inl)) (stage G₂ (f ∘ Sum.inr))
      (fun u => ⟨fun h => ?_, fun h => h.elim (.of_part part_inl) (.of_part part_inr)⟩)
      (fun _ => Met.of_part) (fun _ => Met.of_part) (fun u h => h.not_met ne)
      (fun u h => h.not_met fun x y => (ne y x).symm) (ih₁ _ (hf.part part_inl))
      (ih₂ _ (hf.part part_inr))
    obtain ⟨x | x, hx⟩ := h.1
    · exact .inl (h.part hf.inj part_inl ⟨x, hx⟩)
    · exact .inr (h.part hf.inj part_inr ⟨x, hx⟩)
  | join i j hij _ ih =>
    have hf' := hf.of_join hij
    exact (ih f hf').of_join (active_card hf') (stage _ f) fun u h => h.mono le_sup_left
  | relabel i j _ ih => exact ih f hf.of_relabel

theorem hasChain_of_generated {W : Type} {H : SimpleGraph W} {l : W → Fin k}
    (h : Generated k W H l) (e : triple (twoCliques r) ≃g H) : HasChain r k := by
  have drawn {u v} (a : (triple (twoCliques r)).Adj u v) : Drawn e.symm H u v :=
    ⟨e u, e v, e.symm_apply_apply u, e.symm_apply_apply v, e.map_rel_iff.mpr a⟩
  have all (u) : Done (twoCliques r) e.symm H u :=
    ⟨⟨e (.inl u), e.symm_apply_apply _⟩, fun v a => ⟨0, 1, by decide, ⟨drawn rfl, drawn ⟨rfl, a⟩⟩,
      drawn rfl, drawn ⟨rfl, a⟩⟩⟩
  have fits : Fits (triple (twoCliques r)) e.symm H l := by
    refine ⟨e.symm.injective, fun x y => e.symm.map_rel_iff.mpr, fun x y w _ a n => ?_⟩
    refine (n (e w) (e.symm_apply_apply w) ?_).elim
    rwa [← e.symm.map_rel_iff, e.symm_apply_apply]
  obtain ⟨a, _⟩ := exists_pair_ne A
  obtain ⟨b, _⟩ := exists_pair_ne B
  exact (chained_of_generated h e.symm fits).both ⟨a, all _⟩ ⟨b, all _⟩

end Chain

end MetaMathlibExt.Complexity.NPComplete.CliqueWidth.Internal
