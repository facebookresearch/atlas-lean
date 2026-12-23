/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.Toolkit

/-!
# The exclusive-or gadget
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets

open Equiv Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [CommRing R]

/-- **The exclusive-or gadget.** The $4 \times 4$ matrix indexed by $\{0, 1, 2, 3\}$ with rows
$(0, 0, 1, 0)$, $(1, 1, 1, -1)$, $(1, -1, 1, 1)$ and $(0, 1, 0, 0)$; entry $(a, b)$ is read as
the weight of the edge $a \to b$. -/
def xorGadget : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 1, 0; 1, 1, 1, -1; 1, -1, 1, 1; 0, 1, 0, 0]

/-- **The permanent of the exclusive-or gadget vanishes.** Over every commutative ring, the
permanent of the exclusive-or gadget is $0$. -/
theorem pm_xorGadget : pm (xorGadget : Matrix (Fin 4) (Fin 4) R) = 0 := by
  simp [pm_fin_expand, Fin.sum_univ_succ, pm_fin_zero, xorGadget, Fin.succ]

theorem pm_xorGadget_updateRow_3_0 :
    pm ((xorGadget : Matrix (Fin 4) (Fin 4) R).updateRow 3 (Pi.single 0 1)) = 2 := by
  simp [pm_fin_expand, Fin.sum_univ_succ, pm_fin_zero, xorGadget, Fin.succ, Matrix.updateRow_apply]
  norm_num

theorem pm_xorGadget_updateRow_0_3 :
    pm ((xorGadget : Matrix (Fin 4) (Fin 4) R).updateRow 0 (Pi.single 3 1)) = 2 := by
  simp [pm_fin_expand, Fin.sum_univ_succ, pm_fin_zero, xorGadget, Fin.succ, Matrix.updateRow_apply]
  norm_num

theorem pm_xorGadget_updateRow_0_0 :
    pm ((xorGadget : Matrix (Fin 4) (Fin 4) R).updateRow 0 (Pi.single 0 1)) = 0 := by
  simp [pm_fin_expand, Fin.sum_univ_succ, pm_fin_zero, xorGadget, Fin.succ, Matrix.updateRow_apply]

theorem pm_xorGadget_updateRow_3_3 :
    pm ((xorGadget : Matrix (Fin 4) (Fin 4) R).updateRow 3 (Pi.single 3 1)) = 0 := by
  simp [pm_fin_expand, Fin.sum_univ_succ, pm_fin_zero, xorGadget, Fin.succ, Matrix.updateRow_apply]

theorem pm_xorGadget_updateRow_0_0_3_3 :
    pm (((xorGadget : Matrix (Fin 4) (Fin 4) R).updateRow 0 (Pi.single 0 1)).updateRow 3
      (Pi.single 3 1)) = 0 := by
  simp [pm_fin_expand, Fin.sum_univ_succ, pm_fin_zero, xorGadget, Fin.succ, Matrix.updateRow_apply]

/-- **Splitting a row.** If row $r$ of a square matrix $A$ equals $x + y$, then
$\operatorname{per}(A) =
\operatorname{per}(A[r \leftarrow x]) + \operatorname{per}(A[r \leftarrow y])$, where
$A[r \leftarrow z]$ is $A$ with row $r$ replaced by $z$. -/
theorem pm_split_row (A : Matrix ι ι R) (r : ι) (x y : ι → R) (h : A r = x + y) :
    pm A = pm (A.updateRow r x) + pm (A.updateRow r y) := by
  rw [← pm_updateRow_add, ← h, Matrix.updateRow_eq_self]

/-- **Conservation of crossings.** For a permutation $\sigma$ of a finite type and a finite set
$s$, $|\{i \in s \mid \sigma(i) \notin s\}| = |\{i \notin s \mid \sigma(i) \in s\}|$. -/
theorem card_filter_out_eq (σ : Perm ι) (s : Finset ι) :
    (s.filter fun i => σ i ∉ s).card = (sᶜ.filter fun i => σ i ∈ s).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := s) (fun i => σ i ∈ s)
  have h2 : (Finset.univ.filter fun i => σ i ∈ s).card = s.card := by
    rw [← Finset.card_map σ.toEmbedding]
    congr 1
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    exact ⟨fun ⟨i, hi, hij⟩ => hij ▸ hi, fun hj => ⟨σ.symm j, by simpa using hj, by simp⟩⟩
  have h3 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter
    fun i => σ i ∈ s) (fun i => i ∈ s)
  rw [Finset.filter_filter, Finset.filter_filter, h2] at h3
  have e1 : (Finset.univ.filter fun i => σ i ∈ s ∧ i ∈ s) = s.filter fun i => σ i ∈ s := by
    ext i; simp [and_comm]
  have e2 : (Finset.univ.filter fun i => σ i ∈ s ∧ i ∉ s) = sᶜ.filter fun i => σ i ∈ s := by
    ext i; simp [and_comm]
  rw [e1, e2] at h3
  omega

theorem pm_split_bool (A : Matrix ι ι R) (r : ι) (f : Bool → ι → R) (h : A r = f false + f true) :
    pm A = ∑ b : Bool, pm (A.updateRow r (f b)) := by
  rw [Fintype.sum_bool, add_comm, ← pm_split_row A r _ _ h]

omit [DecidableEq ι] in
/- **A balanced term splits.** If permuting the rows of `Y` by `τ` gives a matrix with no edge
out of the image of `g`, whose block on the image of `g` is `Xg` and which agrees with a matrix
`E` (equal to the identity at every entry in a row or column of the image) elsewhere, then the
permanent of `Y` is `pm Xg * pm E`. -/
theorem pm_eq_mul_of_rows [DecidableEq ι] (g : Fin 4 → ι) (hg : Function.Injective g)
    (Y E : Matrix ι ι R) (Xg : Matrix (Fin 4) (Fin 4) R) (τ : Perm ι)
    (h1 : ∀ a j, (∀ b, g b ≠ j) → Y (τ (g a)) j = 0)
    (h2 : ∀ a b, Y (τ (g a)) (g b) = Xg a b)
    (h3 : ∀ i j, (∀ a, g a ≠ i) → (∀ a, g a ≠ j) → Y (τ i) j = E i j)
    (hE : ∀ i j, ((∃ a, g a = i) ∨ (∃ a, g a = j)) → E i j = if i = j then 1 else 0) :
    pm Y = pm Xg * pm E := by
  rw [← pm_permute_rows τ Y, pm_split (fun i => ∃ a, g a = i) _ (fun i j hi hj => by
    obtain ⟨a, rfl⟩ := hi
    exact h1 a j (fun b hb => hj ⟨b, hb⟩))]
  congr 1
  · rw [show Xg = ((Y.submatrix τ id).submatrix (Subtype.val : {i // ∃ a, g a = i} → ι)
        Subtype.val).submatrix (Equiv.ofInjective g hg : Fin 4 ≃ {i // ∃ a, g a = i})
        (Equiv.ofInjective g hg) from by ext a b; exact (h2 a b).symm]
    exact (pm_reindex _ _).symm
  · rw [pm_eq_pm_subtype (fun i => ¬ ∃ a, g a = i) E (fun i j hij => hE i j (by tauto))]
    congr 1
    ext i j
    exact h3 i j (fun a ha => i.2 ⟨a, ha⟩) (fun a ha => j.2 ⟨a, ha⟩)

section XorLemma

variable (M : Matrix ι ι R) (g : Fin 4 → ι) (u v u' v' : ι)

/-- **The matrix with a gadget isolated.** For a square matrix $M$ indexed by $\iota$ and a map $g :
\{0, 1, 2, 3\} \to \iota$, the matrix with entry $(i, j)$ equal to $\delta_{ij}$ (one if $i = j$,
zero otherwise) when $i$ or $j$ is one of $g(0), \dots, g(3)$, and to $M_{ij}$ otherwise. -/
def xorRest : Matrix ι ι R :=
  Matrix.of fun i j => if (∃ a, g a = i) ∨ (∃ a, g a = j) then (if i = j then 1 else 0) else M i j

-- For Booleans $a, b, c, d$, the matrix obtained from $M$ by replacing four rows, in this order,
-- a later replacement overriding an earlier one of the same row: row $u$ by the unit row at $g(0)$
-- if $a$ is true, and otherwise by row $u$ of $M$ with entry $g(0)$ set to zero; row $v$ by the
-- unit row at $g(3)$ if $b$ is true, and otherwise by row $v$ of $M$ with entry $g(3)$ set to zero;
-- row $g(0)$ by the unit row at $v'$ if $c$ is true, and otherwise by row $g(0)$ of $M$ with entry
-- $v'$ set to zero; and row $g(3)$ by the unit row at $u'$ if $d$ is true, and otherwise by row
-- $g(3)$ of $M$ with entry $u'$ set to zero.
def xorTerm (a b c d : Bool) : Matrix ι ι R :=
  (((M.updateRow u (if a then Pi.single (g 0) 1 else Function.update (M u) (g 0) 0)).updateRow v
    (if b then Pi.single (g 3) 1 else Function.update (M v) (g 3) 0)).updateRow (g 0)
    (if c then Pi.single v' 1 else Function.update (M (g 0)) v' 0)).updateRow (g 3)
    (if d then Pi.single u' 1 else Function.update (M (g 3)) u' 0)

variable {M g u v u' v'}

/-- **Hypotheses of the exclusive-or lemma.** For a square matrix $M$ indexed by $\iota$, a map
$g : \{0, 1, 2, 3\} \to \iota$ and vertices $u, v, u', v'$: $g$ is injective; none of
$u, v, u', v'$ is a value of $g$; $u \ne v$ and $u' \ne v'$; $M_{g(a), g(b)}$ is entry $(a, b)$
of the exclusive-or gadget for all $a, b$; for every $j$ that is not a value of $g$,
$M_{g(a), j} = [a = 0 \wedge j = v'] + [a = 3 \wedge j = u']$; for every $i$ that is not a value
of $g$, $M_{i, g(b)} = [i = u \wedge b = 0] + [i = v \wedge b = 3]$; and
$M_{uu'} = M_{vv'} = 0$. Here $[P]$ is $1$ if $P$ holds and $0$ otherwise. -/
structure XorSpec (M : Matrix ι ι R) (g : Fin 4 → ι) (u v u' v' : ι) : Prop where
  inj : Function.Injective g
  hu : ∀ a, g a ≠ u
  hv : ∀ a, g a ≠ v
  hu' : ∀ a, g a ≠ u'
  hv' : ∀ a, g a ≠ v'
  huv : u ≠ v
  huv' : u' ≠ v'
  gad : ∀ a b, M (g a) (g b) = xorGadget a b
  out : ∀ a j, (∀ b, g b ≠ j) →
    M (g a) j = (if a = 0 ∧ j = v' then 1 else 0) + (if a = 3 ∧ j = u' then 1 else 0)
  inn : ∀ i b, (∀ a, g a ≠ i) →
    M i (g b) = (if i = u ∧ b = 0 then 1 else 0) + (if i = v ∧ b = 3 then 1 else 0)
  uu : M u u' = 0
  vv : M v v' = 0

theorem pm_eq_sum_xorTerm (h : XorSpec M g u v u' v') :
    pm M = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, pm (xorTerm M g u v u' v' a b c d) := by
  have g03 : g 0 ≠ g 3 := fun e => by simpa using h.inj e
  have hMu : M u = Function.update (M u) (g 0) 0 + Pi.single (g 0) 1 := by
    ext j
    by_cases hj : j = g 0
    · subst hj; simp [h.inn u 0 h.hu]
    · simp [hj]
  have hMv : M v = Function.update (M v) (g 3) 0 + Pi.single (g 3) 1 := by
    ext j
    by_cases hj : j = g 3
    · subst hj; simp [h.inn v 3 h.hv]
    · simp [hj]
  have hM0 : M (g 0) = Function.update (M (g 0)) v' 0 + Pi.single v' 1 := by
    ext j
    by_cases hj : j = v'
    · subst hj; simp [h.out 0 _ h.hv']
    · simp [hj]
  have hM3 : M (g 3) = Function.update (M (g 3)) u' 0 + Pi.single u' 1 := by
    ext j
    by_cases hj : j = u'
    · subst hj; simp [h.out 3 _ h.hu', h.huv']
    · simp [hj]
  have gu0 := h.hu 0
  have gv0 := h.hv 0
  have gu3 := h.hu 3
  have gv3 := h.hv 3
  unfold xorTerm
  rw [pm_split_bool M u (fun a => if a then Pi.single (g 0) 1 else Function.update (M u) (g 0) 0)
    (by simpa using hMu)]
  refine Fintype.sum_congr _ _ fun a => ?_
  rw [pm_split_bool _ v (fun b => if b then Pi.single (g 3) 1 else Function.update (M v) (g 3) 0)
    (by rw [Matrix.updateRow_ne h.huv.symm]; simpa using hMv)]
  refine Fintype.sum_congr _ _ fun b => ?_
  rw [pm_split_bool _ (g 0)
    (fun c => if c then Pi.single v' 1 else Function.update (M (g 0)) v' 0) (by
    rw [Matrix.updateRow_ne gv0, Matrix.updateRow_ne gu0]; simpa using hM0)]
  refine Fintype.sum_congr _ _ fun c => ?_
  rw [pm_split_bool _ (g 3)
    (fun d => if d then Pi.single u' 1 else Function.update (M (g 3)) u' 0) (by
    rw [Matrix.updateRow_ne g03.symm, Matrix.updateRow_ne gv3, Matrix.updateRow_ne gu3]
    simpa using hM3)]

omit [Fintype ι] in
theorem xorTerm_apply (a b c d : Bool) (i j : ι) :
    xorTerm M g u v u' v' a b c d i j =
      if i = g 3 then (if d then (if j = u' then 1 else 0) else if j = u' then 0 else M (g 3) j)
      else if i = g 0 then
        (if c then (if j = v' then 1 else 0) else if j = v' then 0 else M (g 0) j)
      else if i = v then (if b then (if j = g 3 then 1 else 0) else if j = g 3 then 0 else M v j)
      else if i = u then (if a then (if j = g 0 then 1 else 0) else if j = g 0 then 0 else M u j)
      else M i j := by
  simp only [xorTerm, Matrix.updateRow_apply]
  split_ifs <;> simp_all

-- Unbalanced terms vanish. Under `XorSpec M g u v u' v'`, for Booleans $a, b, c, d$ with
-- $[a] + [b] \ne [c] + [d]$, where $[x]$ is $1$ if $x$ is true and $0$ otherwise, the matrix
-- `xorTerm M g u v u' v' a b c d` has permanent zero.
theorem pm_xorTerm_eq_zero (h : XorSpec M g u v u' v') (a b c d : Bool)
    (hne : a.toNat + b.toNat ≠ c.toNat + d.toNat) :
    pm (xorTerm M g u v u' v' a b c d) = 0 := by
  have g03 : g 0 ≠ g 3 := fun e => by simpa using h.inj e
  have huv := h.huv
  have huv' := h.huv'
  unfold pm
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_contra hp
  have hσ : ∀ i, xorTerm M g u v u' v' a b c d i (σ i) ≠ 0 := fun i hi =>
    hp (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  set s : Finset ι := Finset.univ.image g with hs_def
  have hs : ∀ j, j ∈ s ↔ ∃ a, g a = j := fun j => by simp [hs_def]
  have hin : (sᶜ.filter fun i => σ i ∈ s) =
      (if a then {u} else ∅) ∪ (if b then {v} else ∅) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_compl, hs, Finset.mem_union]
    constructor
    · rintro ⟨hi, b', hb'⟩
      push Not at hi
      have := hσ i
      rw [xorTerm_apply, ← hb', ite_eq_right (hi 3).symm, ite_eq_right (hi 0).symm] at this
      by_cases hiv : i = v
      · subst hiv
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at this
          rw [h.inn _ _ h.hv] at this
          split_ifs at this <;> simp_all
        · simp
      · by_cases hiu : i = u
        · subst hiu
          cases a
          · simp only [hiv, Bool.false_eq_true, ↓reduceIte] at this
            rw [h.inn _ _ h.hu] at this
            split_ifs at this <;> simp_all
          · simp
        · rw [ite_eq_right hiv, ite_eq_right hiu, h.inn _ _ hi] at this
          simp [hiv, hiu] at this
    · intro hi
      rcases hi with hi | hi
      · split_ifs at hi with ha
        · rw [Finset.mem_singleton.1 hi]
          refine ⟨fun ⟨a, ha⟩ => h.hu a ha, 0, ?_⟩
          have := hσ u
          rw [xorTerm_apply, ite_eq_right (h.hu 3).symm, ite_eq_right (h.hu 0).symm,
            ite_eq_right h.huv,
            ite_eq_left rfl, ite_eq_left ha] at this
          split_ifs at this with he
          · exact he.symm
          · exact absurd rfl this
        · simp at hi
      · split_ifs at hi with hb
        · rw [Finset.mem_singleton.1 hi]
          refine ⟨fun ⟨a, ha⟩ => h.hv a ha, 3, ?_⟩
          have := hσ v
          rw [xorTerm_apply, ite_eq_right (h.hv 3).symm, ite_eq_right (h.hv 0).symm,
            ite_eq_left rfl,
            ite_eq_left hb] at this
          split_ifs at this with he
          · exact he.symm
          · exact absurd rfl this
        · simp at hi
  have hout : (s.filter fun i => σ i ∉ s) =
      (if c then {g 0} else ∅) ∪ (if d then {g 3} else ∅) := by
    ext i
    simp only [Finset.mem_filter, hs, Finset.mem_union]
    constructor
    · rintro ⟨⟨a', rfl⟩, hj⟩
      push Not at hj
      have := hσ (g a')
      rw [xorTerm_apply] at this
      obtain rfl | rfl | rfl | rfl : a' = 0 ∨ a' = 1 ∨ a' = 2 ∨ a' = 3 := by
        fin_cases a' <;> simp
      · simp only [g03, ↓reduceIte] at this
        cases c
        · simp only [Bool.false_eq_true, ↓reduceIte] at this
          rw [h.out _ _ hj] at this
          split_ifs at this <;> simp_all
        · simp
      · have h1 : g 1 ≠ g 3 := fun e => by simpa using h.inj e
        have h2 : g 1 ≠ g 0 := fun e => by simpa using h.inj e
        simp only [h1, h2, ↓reduceIte, h.hv 1, h.hu 1] at this
        rw [h.out _ _ hj] at this
        simp at this
      · have h1 : g 2 ≠ g 3 := fun e => by simpa using h.inj e
        have h2 : g 2 ≠ g 0 := fun e => by simpa using h.inj e
        simp only [h1, h2, ↓reduceIte, h.hv 2, h.hu 2] at this
        rw [h.out _ _ hj] at this
        simp at this
      · simp only [↓reduceIte] at this
        cases d
        · simp only [Bool.false_eq_true, ↓reduceIte] at this
          rw [h.out _ _ hj] at this
          split_ifs at this <;> simp_all
        · simp
    · intro hi
      rcases hi with hi | hi
      · split_ifs at hi with hc
        · rw [Finset.mem_singleton.1 hi]
          refine ⟨⟨0, rfl⟩, ?_⟩
          have := hσ (g 0)
          rw [xorTerm_apply, ite_eq_right g03, ite_eq_left rfl, ite_eq_left hc] at this
          split_ifs at this with he
          · rw [he]; exact fun ⟨a', ha'⟩ => h.hv' a' ha'
          · exact absurd rfl this
        · simp at hi
      · split_ifs at hi with hd
        · rw [Finset.mem_singleton.1 hi]
          refine ⟨⟨3, rfl⟩, ?_⟩
          have := hσ (g 3)
          rw [xorTerm_apply, ite_eq_left rfl, ite_eq_left hd] at this
          split_ifs at this with he
          · rw [he]; exact fun ⟨a', ha'⟩ => h.hu' a' ha'
          · exact absurd rfl this
        · simp at hi
  have hc := card_filter_out_eq σ s
  rw [hin, hout] at hc
  apply hne
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [Finset.card_insert_of_notMem]

omit [Fintype ι] in
theorem XorSpec.facts (h : XorSpec M g u v u' v') :
    (∀ a, g a ≠ u) ∧ (∀ a, u ≠ g a) ∧ (∀ a, g a ≠ v) ∧ (∀ a, v ≠ g a) ∧ (∀ a, g a ≠ u') ∧
    (∀ a, u' ≠ g a) ∧ (∀ a, g a ≠ v') ∧ (∀ a, v' ≠ g a) ∧ (∀ a b, g a = g b ↔ a = b) ∧
    u ≠ v ∧ v ≠ u ∧ u' ≠ v' ∧ v' ≠ u' :=
  ⟨h.hu, fun a e => h.hu a e.symm, h.hv, fun a e => h.hv a e.symm, h.hu',
    fun a e => h.hu' a e.symm, h.hv', fun a e => h.hv' a e.symm, fun _ _ => h.inj.eq_iff,
    h.huv, h.huv.symm, h.huv', h.huv'.symm⟩

omit [Fintype ι] in
theorem xorRest_apply_of (i j : ι) (hi : ∀ a, g a ≠ i) (hj : ∀ a, g a ≠ j) :
    xorRest M g i j = M i j := by
  simp only [xorRest, Matrix.of_apply]
  rw [ite_eq_right (by push Not; exact ⟨hi, hj⟩)]

omit [Fintype ι] in
theorem xorRest_apply_left (i j : ι) (hi : ∃ a, g a = i) :
    xorRest M g i j = if i = j then 1 else 0 := by
  simp only [xorRest, Matrix.of_apply]
  rw [ite_eq_left (Or.inl hi)]

omit [Fintype ι] in
theorem xorRest_apply_right (i j : ι) (hj : ∃ a, g a = j) :
    xorRest M g i j = if i = j then 1 else 0 := by
  simp only [xorRest, Matrix.of_apply]
  rw [ite_eq_left (Or.inr hj)]

omit [Fintype ι] in
theorem xorRest_identity (i j : ι) (hij : (∃ a, g a = i) ∨ (∃ a, g a = j)) :
    xorRest M g i j = if i = j then 1 else 0 := by
  rcases hij with hi | hj
  · exact xorRest_apply_left i j hi
  · exact xorRest_apply_right i j hj

omit [Fintype ι] in
theorem updateRow_identity (E : Matrix ι ι R)
    (hE : ∀ i j, ((∃ a, g a = i) ∨ (∃ a, g a = j)) → E i j = if i = j then 1 else 0)
    (r t : ι) (hr : ∀ a, g a ≠ r) (ht : ∀ a, g a ≠ t) (i j : ι)
    (hij : (∃ a, g a = i) ∨ (∃ a, g a = j)) :
    (E.updateRow r (Pi.single t 1)) i j = if i = j then 1 else 0 := by
  by_cases hir : i = r
  · subst hir
    rcases hij with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact absurd ha (hr a)
    · subst ha
      simp [ht a, (hr a).symm]
  · rw [Matrix.updateRow_ne hir]
    exact hE i j hij

theorem pm_xorTerm_tfft (h : XorSpec M g u v u' v') :
    pm (xorTerm M g u v u' v' true false false true) =
      2 * pm ((xorRest M g).updateRow u (Pi.single u' 1)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ := h.facts
  rw [pm_eq_mul_of_rows g h.inj _ ((xorRest M g).updateRow u (Pi.single u' 1))
    (xorGadget.updateRow 3 (Pi.single 0 1)) (Equiv.swap u (g 3)), pm_xorGadget_updateRow_3_0]
  · intro a j hj
    have := h.out a j hj
    have hj' : ∀ b, j ≠ g b := fun b e => hj b e.symm
    rw [xorTerm_apply]
    fin_cases a <;> simp_all [Equiv.swap_apply_def]
  · intro a b
    fin_cases a <;> fin_cases b <;>
      simp [xorTerm_apply, Equiv.swap_apply_def, h.gad, xorGadget, Matrix.updateRow_apply, *]
  · intro i j hi hj
    have hi' : ∀ a, i ≠ g a := fun a e => hi a e.symm
    have hj' : ∀ a, j ≠ g a := fun a e => hj a e.symm
    rw [xorTerm_apply]
    by_cases hiu : i = u <;> by_cases hiv : i = v <;>
      simp_all [Equiv.swap_apply_def, Matrix.updateRow_apply, xorRest_apply_of, Pi.single_apply]
  · exact updateRow_identity _ xorRest_identity u u' h.hu h.hu'

theorem pm_xorTerm_fttf (h : XorSpec M g u v u' v') :
    pm (xorTerm M g u v u' v' false true true false) =
      2 * pm ((xorRest M g).updateRow v (Pi.single v' 1)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ := h.facts
  rw [pm_eq_mul_of_rows g h.inj _ ((xorRest M g).updateRow v (Pi.single v' 1))
    (xorGadget.updateRow 0 (Pi.single 3 1)) (Equiv.swap v (g 0)), pm_xorGadget_updateRow_0_3]
  · intro a j hj
    have := h.out a j hj
    have hj' : ∀ b, j ≠ g b := fun b e => hj b e.symm
    rw [xorTerm_apply]
    fin_cases a <;> simp_all [Equiv.swap_apply_def]
  · intro a b
    fin_cases a <;> fin_cases b <;>
      simp [xorTerm_apply, Equiv.swap_apply_def, h.gad, xorGadget, Matrix.updateRow_apply, *]
  · intro i j hi hj
    have hi' : ∀ a, i ≠ g a := fun a e => hi a e.symm
    have hj' : ∀ a, j ≠ g a := fun a e => hj a e.symm
    rw [xorTerm_apply]
    by_cases hiu : i = u <;> by_cases hiv : i = v <;>
      simp_all [Equiv.swap_apply_def, Matrix.updateRow_apply, xorRest_apply_of, Pi.single_apply]
  · exact updateRow_identity _ xorRest_identity v v' h.hv h.hv'

theorem pm_xorTerm_tftf (h : XorSpec M g u v u' v') :
    pm (xorTerm M g u v u' v' true false true false) = 0 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ := h.facts
  rw [pm_eq_mul_of_rows g h.inj _ ((xorRest M g).updateRow u (Pi.single v' 1))
    (xorGadget.updateRow 0 (Pi.single 0 1)) (Equiv.swap u (g 0)), pm_xorGadget_updateRow_0_0,
    zero_mul]
  · intro a j hj
    have := h.out a j hj
    have hj' : ∀ b, j ≠ g b := fun b e => hj b e.symm
    rw [xorTerm_apply]
    fin_cases a <;> simp_all [Equiv.swap_apply_def]
  · intro a b
    fin_cases a <;> fin_cases b <;>
      simp [xorTerm_apply, Equiv.swap_apply_def, h.gad, xorGadget, Matrix.updateRow_apply, *]
  · intro i j hi hj
    have hi' : ∀ a, i ≠ g a := fun a e => hi a e.symm
    have hj' : ∀ a, j ≠ g a := fun a e => hj a e.symm
    rw [xorTerm_apply]
    by_cases hiu : i = u <;> by_cases hiv : i = v <;>
      simp_all [Equiv.swap_apply_def, Matrix.updateRow_apply, xorRest_apply_of, Pi.single_apply]
  · exact updateRow_identity _ xorRest_identity u v' h.hu h.hv'

theorem pm_xorTerm_ftft (h : XorSpec M g u v u' v') :
    pm (xorTerm M g u v u' v' false true false true) = 0 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ := h.facts
  rw [pm_eq_mul_of_rows g h.inj _ ((xorRest M g).updateRow v (Pi.single u' 1))
    (xorGadget.updateRow 3 (Pi.single 3 1)) (Equiv.swap v (g 3)), pm_xorGadget_updateRow_3_3,
    zero_mul]
  · intro a j hj
    have := h.out a j hj
    have hj' : ∀ b, j ≠ g b := fun b e => hj b e.symm
    rw [xorTerm_apply]
    fin_cases a <;> simp_all [Equiv.swap_apply_def]
  · intro a b
    fin_cases a <;> fin_cases b <;>
      simp [xorTerm_apply, Equiv.swap_apply_def, h.gad, xorGadget, Matrix.updateRow_apply, *]
  · intro i j hi hj
    have hi' : ∀ a, i ≠ g a := fun a e => hi a e.symm
    have hj' : ∀ a, j ≠ g a := fun a e => hj a e.symm
    rw [xorTerm_apply]
    by_cases hiu : i = u <;> by_cases hiv : i = v <;>
      simp_all [Equiv.swap_apply_def, Matrix.updateRow_apply, xorRest_apply_of, Pi.single_apply]
  · exact updateRow_identity _ xorRest_identity v u' h.hv h.hu'

set_option linter.unusedSimpArgs false in
theorem pm_xorTerm_ffff (h : XorSpec M g u v u' v') :
    pm (xorTerm M g u v u' v' false false false false) = 0 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ := h.facts
  rw [pm_eq_mul_of_rows g h.inj _ (xorRest M g)
    (xorGadget) (Equiv.refl ι), pm_xorGadget, zero_mul]
  · intro a j hj
    have := h.out a j hj
    have hj' : ∀ b, j ≠ g b := fun b e => hj b e.symm
    rw [xorTerm_apply]
    fin_cases a <;> simp_all [Equiv.swap_apply_def]
  · intro a b
    fin_cases a <;> fin_cases b <;>
      simp [xorTerm_apply, Equiv.swap_apply_def, h.gad, xorGadget, Matrix.updateRow_apply, *]
  · intro i j hi hj
    have hi' : ∀ a, i ≠ g a := fun a e => hi a e.symm
    have hj' : ∀ a, j ≠ g a := fun a e => hj a e.symm
    rw [xorTerm_apply]
    by_cases hiu : i = u <;> by_cases hiv : i = v <;>
      simp_all [Equiv.swap_apply_def, Matrix.updateRow_apply, xorRest_apply_of, Pi.single_apply]
  · exact xorRest_identity

theorem pm_xorTerm_tttt (h : XorSpec M g u v u' v') :
    pm (xorTerm M g u v u' v' true true true true) = 0 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ := h.facts
  rw [pm_eq_mul_of_rows g h.inj _
    (((xorRest M g).updateRow u (Pi.single v' 1)).updateRow v (Pi.single u' 1))
    ((xorGadget.updateRow 0 (Pi.single 0 1)).updateRow 3 (Pi.single 3 1))
    (Equiv.swap u (g 0) * Equiv.swap v (g 3)), pm_xorGadget_updateRow_0_0_3_3, zero_mul]
  · intro a j hj
    have := h.out a j hj
    have hj' : ∀ b, j ≠ g b := fun b e => hj b e.symm
    rw [xorTerm_apply]
    fin_cases a <;> simp_all [Equiv.swap_apply_def]
  · intro a b
    fin_cases a <;> fin_cases b <;>
      simp [xorTerm_apply, Equiv.swap_apply_def, h.gad, xorGadget, Matrix.updateRow_apply, *]
  · intro i j hi hj
    have hi' : ∀ a, i ≠ g a := fun a e => hi a e.symm
    have hj' : ∀ a, j ≠ g a := fun a e => hj a e.symm
    rw [xorTerm_apply]
    by_cases hiu : i = u <;> by_cases hiv : i = v <;>
      simp_all [Equiv.swap_apply_def, Matrix.updateRow_apply, xorRest_apply_of, Pi.single_apply]
  · exact updateRow_identity _ (updateRow_identity _ xorRest_identity u v' h.hu h.hv') v u'
      h.hv h.hu'

/-- **The exclusive-or lemma.** Let $M$, $g$ and $u, v, u', v'$ satisfy the hypotheses of the
exclusive-or lemma: $g$ embeds the exclusive-or gadget, whose only edges to and from the other
vertices are $u \to g(0)$, $g(3) \to u'$, $v \to g(3)$ and $g(0) \to v'$, all of weight one,
with $u \ne v$, $u' \ne v'$ and $M_{uu'} = M_{vv'} = 0$. Let $R$ be the matrix equal to the
identity in the rows and columns of $g(0), \dots, g(3)$ and to $M$ elsewhere, and let
$R[r \leftarrow e_t]$ be $R$ with row $r$ replaced by the unit row at $t$. Then
$\operatorname{per}(M) = 2 \operatorname{per}(R[u \leftarrow e_{u'}]) +
2 \operatorname{per}(R[v \leftarrow e_{v'}])$. -/
theorem pm_xor (h : XorSpec M g u v u' v') :
    pm M = 2 * pm ((xorRest M g).updateRow u (Pi.single u' 1)) +
      2 * pm ((xorRest M g).updateRow v (Pi.single v' 1)) := by
  rw [pm_eq_sum_xorTerm h]
  simp only [Fintype.sum_bool]
  rw [pm_xorTerm_tfft h, pm_xorTerm_fttf h, pm_xorTerm_tftf h, pm_xorTerm_ftft h,
    pm_xorTerm_ffff h, pm_xorTerm_tttt h]
  simp only [pm_xorTerm_eq_zero h true true true false (by decide),
    pm_xorTerm_eq_zero h true true false true (by decide),
    pm_xorTerm_eq_zero h true true false false (by decide),
    pm_xorTerm_eq_zero h true false true true (by decide),
    pm_xorTerm_eq_zero h true false false false (by decide),
    pm_xorTerm_eq_zero h false true true true (by decide),
    pm_xorTerm_eq_zero h false true false false (by decide),
    pm_xorTerm_eq_zero h false false true true (by decide),
    pm_xorTerm_eq_zero h false false true false (by decide),
    pm_xorTerm_eq_zero h false false false true (by decide)]
  ring

end XorLemma

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets
