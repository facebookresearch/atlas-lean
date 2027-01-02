/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.Omnitig
public import Cslib.Algorithms.Lean.TimeM
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find

/-!
# Extension property of omnitigs

An omnitig is a walk `e₀ … e_t` with no forbidden path: no nonempty path from the tail of some
`e_j` to the head of some `e_{i-1}`, with `1 ≤ i ≤ j ≤ t`, whose first arc differs from `e_j` and
whose last arc differs from `e_{i-1}` (`Cslib.Bioinformatics.Assembly.Omnitig`). When a circular
edge-covering walk exists, the omnitigs are exactly the nonempty walks that occur in all of them
(`IsOmnitig.isSafe`, `isOmnitig_of_isSafe`). Cairo,
Rizzi, Tomescu and Zirondelli extend an omnitig `fW` that starts with a join arc `f`, an arc whose
head has in-degree at least two, one arc at a time. Their Extension Property states that `fWg` is
an omnitig exactly when `g` is the only arc leaving the end of `fW` from whose head `h(f)` can be
reached in `G ∖ f`, so that one reachability query per candidate arc decides each step. As
stated, it needs two corrections (see the design notes).

## Main results

* `isOmnitig_extension_property`: let `G` be a multigraph in which every node reaches every node
  by a walk, `f` an arc such that some other arc has the same head, and `f :: W` an omnitig.
  (1a) If `fWg` is an omnitig, then `g ≠ f`, and `g` is the only arc other than `f` that leaves the
  end of `fW` and from whose head a walk avoiding `f` leads to `h(f)`. (1b) Conversely, if no arc
  of `W` has head `h(f)` and `g` is the only such arc, then `fWg` is an omnitig. (2) At most one arc
  `g` makes `fWg` an omnitig. (3) The step `extensionStep`, given a duplicate-free list of the
  arcs other than `f` leaving the end of `fW` and an oracle that answers those reachability
  questions, makes one query per arc of the list, and, when no arc of `W` has head `h(f)`, it
  returns the arc that extends `fW`, if any.

## Design notes

* The graph `G ∖ f` is not built: its walks are the walks of `G` that avoid `f`. Reachability is
  stated with walks, which may be empty, as the source's paths may be; `exists_walk_avoiding_iff`
  turns such a walk into a path.
* The source assumes `G` finite and not a single closed path. Neither is needed: every node of a
  closed path has in-degree one, so a join arc already rules that case out.
* The source's Theorem 6 states the equivalence of (1a) and (1b) for every omnitig `fW` and every
  arc `g` of `G`. As written, both implications fail.
  - The forward implication fails in the multigraph with one node and two loops `a`, `b`, with
    `f = a` and `W = []`: the walk `[a, b]` is an omnitig, although `a` itself also leaves the end
    of `fW` and reaches `h(f)` in `G ∖ f` by the empty walk. So `g` must range over the arcs other
    than `f`; with that change the forward implication (1a) holds for every omnitig `fW`.
  - The converse fails in the multigraph with nodes `p`, `q`, `r` and arcs `f : p → q`,
    `y : q → r`, `f' : r → q`, `z : r → p`, with `W = [y, f', y]`. Then `fW` is an omnitig, and
    `f'` is the only arc that leaves `r` and from whose head `q = h(f)` is reachable in `G ∖ f`;
    yet `[z, f]` is a forbidden path for `fWf'`.
  - With `g` ranging over the arcs other than `f`, the converse still fails in the one-node
    multigraph for `W = [b]`: `b` is the only arc other than `f` that qualifies, yet `[a, b, b]`
    is not an omnitig (the loop `a` is a forbidden path). So the converse needs a condition on
    `W`.

  The source's proof of its Lemma 30 indexes the nodes of `W` as those of a path. When no arc of
  `W` has head `h(f)`, `W` is a prefix of every closed path through a sibling join arc of `f` (an
  argument of the source's Lemma 16), hence a path, and the argument goes through. This
  condition is sufficient, not necessary.
* Running time: statement (3) counts oracle queries in Cslib's cost monad `TimeM`, one tick per
  query. The source's linear preprocessing and constant query time (the data structure of
  Georgiadis et al., its Theorem 7) and its constant-degree transformation (its Section 6.1) are
  not proved here; they are statable with `TimeM`.

## References

* M. Cairo, R. Rizzi, A. I. Tomescu and E. C. Zirondelli, *Genome assembly, from practice to
  theory: safe, complete and linear-time*, ICALP 2021, LIPIcs 198, 43:1–43:18; arXiv:2002.10498v3,
  whose numbering is used here: Section 3 (walks and paths), Theorem 6 and its proof in Section 5
  (with Lemma 30), Lemma 16, Theorem 7, Section 6.1, and Algorithms 1 and 4.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Assembly.Omnitig

variable {V E : Type*} (G : Multigraph V E)

-- After the last occurrence of `b`, a walk avoids `b`.
private theorem walkFrom_after_last (b : E) {u v : V} {s : List E} (hs : WalkFrom G u v s) :
    b ∉ s ∨ ∃ t, WalkFrom G (G.tgt b) v t ∧ b ∉ t ∧ t ⊆ s := by
  induction s generalizing u with
  | nil => exact Or.inl (by simp)
  | cons e es ih =>
    rcases ih hs.2 with h | ⟨t, ht, htb, hts⟩
    · by_cases heb : e = b
      · subst heb
        exact Or.inr ⟨es, hs.2, h, List.subset_cons_self _ _⟩
      · exact Or.inl (by simp [List.mem_cons, h, Ne.symm heb])
    · exact Or.inr ⟨t, ht, htb, fun x hx => List.mem_cons_of_mem _ (hts hx)⟩

-- Before the first occurrence of `b`, a walk avoids `b`.
private theorem walkFrom_before_first (b : E) {u v : V} {s : List E} (hs : WalkFrom G u v s)
    (hb : b ∈ s) : ∃ t, WalkFrom G u (G.src b) t ∧ b ∉ t ∧ t ⊆ s := by
  induction s generalizing u with
  | nil => simp at hb
  | cons e es ih =>
    by_cases heb : e = b
    · subst heb
      exact ⟨[], hs.1.symm, by simp, List.nil_subset _⟩
    · have hb' : b ∈ es := by
        rcases List.mem_cons.mp hb with h | h
        · exact absurd h.symm heb
        · exact h
      obtain ⟨t, ht, htb, hts⟩ := ih hs.2 hb'
      exact ⟨e :: t, ⟨hs.1, ht⟩, by simp [List.mem_cons, Ne.symm heb, htb],
        List.cons_subset_cons _ hts⟩

-- In a strongly connected multigraph, a sibling `f'` of `f` closes a closed path through
-- `h(f)` that avoids `f`.
private theorem exists_closedPath_sibling (hG : ∀ u v : V, ∃ p, WalkFrom G u v p) {f f' : E}
    (hff : f' ≠ f) (ht : G.tgt f' = G.tgt f) :
    ∃ C, IsPath G C ∧ WalkFrom G (G.tgt f) (G.tgt f) C ∧ f ∉ C ∧ f' ∈ C.getLast? := by
  obtain ⟨s, hs⟩ := hG (G.tgt f) (G.src f')
  obtain ⟨s', hs', hfs'⟩ : ∃ s', WalkFrom G (G.tgt f) (G.src f') s' ∧ f ∉ s' := by
    rcases walkFrom_after_last G f hs with h | ⟨t, ht, htf, -⟩
    · exact ⟨s, hs, h⟩
    · exact ⟨t, ht, htf⟩
  obtain ⟨q, hq, hqf, hqn, hqu⟩ := hs'.exists_simple hfs'
  have hwalk : WalkFrom G (G.tgt f) (G.tgt f) (q ++ [f']) :=
    hq.append ⟨rfl, ht⟩
  refine ⟨q ++ [f'], isPath_append_singleton hwalk hqn hqu hqu ht, hwalk, ?_, by simp⟩
  simp [hqf, Ne.symm hff]

private theorem walk_chain_at {l : List E} (h : IsWalk G l) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k < l.length) :
    G.tgt (l[k - 1]'(by omega)) = G.src l[k] := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simpa using List.isChain_iff_getElem.mp h m hk

/-- In a path `p` with first edge `e₀`, no edge at a positive index `k < p.length` has the
same source as `e₀`. -/
private theorem path_src_ne_head {p : List E} (hp : IsPath G p) {e₀ : E} (he₀ : e₀ ∈ p.head?)
    {k : ℕ} (hk : k < p.length) (hpos : 0 < k) : G.src p[k] ≠ G.src e₀ := by
  intro heq
  apply hp.2.2.2 e₀ he₀
  rw [← heq, ← walk_chain_at G hp.2.1 hpos hk]
  have hb : k - 1 < (p.map G.tgt).dropLast.length := by simp; omega
  simpa only [List.getElem_dropLast, List.getElem_map] using List.getElem_mem hb

-- In a path, the source of an edge determines its position.
private theorem path_src_inj {p : List E} (hp : IsPath G p) {k₁ k₂ : ℕ} (h₁ : k₁ < p.length)
    (h₂ : k₂ < p.length) (h : G.src p[k₁] = G.src p[k₂]) : k₁ = k₂ := by
  have hsrc : ∀ k (hk : k < p.length), 0 < k → G.src p[k] = G.tgt p[k - 1] :=
    fun k hk hpos => (walk_chain_at G hp.2.1 hpos hk).symm
  have h0 : p[0] ∈ p.head? := by simp [List.head?_eq_getElem?]
  rcases Nat.eq_zero_or_pos k₁ with hk₁ | hk₁ <;> rcases Nat.eq_zero_or_pos k₂ with hk₂ | hk₂
  · omega
  · subst hk₁
    exact absurd h.symm (path_src_ne_head G hp h0 h₂ hk₂)
  · subst hk₂
    exact absurd h (path_src_ne_head G hp h0 h₁ hk₁)
  · rw [hsrc k₁ h₁ hk₁, hsrc k₂ h₂ hk₂] at h
    have hm₁ : k₁ - 1 < (p.map G.tgt).length := by simp; omega
    have hm₂ : k₂ - 1 < (p.map G.tgt).length := by simp; omega
    have heq : (p.map G.tgt)[k₁ - 1] = (p.map G.tgt)[k₂ - 1] := by
      simpa only [List.getElem_map] using h
    have := hp.2.2.1.getElem_inj_iff.mp heq
    omega

-- Indexing facts for `f :: W ++ [g]`.
private theorem getElem_ext_zero {f g : E} {W : List E} (h : 0 < (f :: W ++ [g]).length) :
    (f :: W ++ [g])[0] = f := rfl

private theorem getElem_ext_last {f g : E} {W : List E}
    (h : W.length + 1 < (f :: W ++ [g]).length) :
    (f :: W ++ [g])[W.length + 1] = g := by
  simp

/-- If `f :: W ++ g :: D` is a walk, the edge `g` leaves the last node of `f :: W`. -/
private theorem src_last_of_isWalk {f g : E} {W D : List E} (h : IsWalk G (f :: W ++ g :: D)) :
    G.src g = G.tgt ((f :: W).getLast (List.cons_ne_nil f W)) :=
  ((List.isChain_append.mp h).2.2 _ (List.getLast?_eq_some_getLast _) g rfl).symm

/-- Let `f :: W` be an omnitig such that no edge of `W` has head `h(f)`. A closed path `C` from
`h(f)` to `h(f)` that avoids `f` begins with `W` and continues after it: `C = W ++ c :: D` for some
edge `c` and list `D`. -/
private theorem omnitig_tail_prefix {f : E} {W : List E} (hw : IsOmnitig G (f :: W))
    (hW : ∀ e ∈ W, G.tgt e ≠ G.tgt f) {C : List E} (hC : IsPath G C)
    (hCw : WalkFrom G (G.tgt f) (G.tgt f) C) (hCf : f ∉ C) : ∃ c D, C = W ++ c :: D := by
  suffices h : ∀ m ≤ W.length, ∃ c D, C = W.take m ++ c :: D by simpa using h W.length le_rfl
  intro m hm
  induction m with
  | zero => exact ⟨_, _, (List.cons_head_tail hC.1).symm⟩
  | succ m ih =>
    obtain ⟨c, D, rfl⟩ := ih (by omega)
    obtain ⟨z, -, hcD⟩ := hCw.exists_of_append
    have hd := List.getLast?_eq_some_getLast (List.cons_ne_nil c D)
    have hcW : c = W[m] := by
      by_contra hne
      have hfC : IsWalk G (f :: W.take m ++ c :: D) :=
        WalkFrom.isWalk (u := G.src f) (v := G.tgt f) ⟨rfl, hCw⟩
      have hfW : IsWalk G (f :: W.take m ++ W[m] :: W.drop (m + 1)) := by simpa using hw.2.1
      exact hw.2.2 1 (m + 1) le_rfl (by omega) (by simp; omega) (c :: D)
        (by simpa [Nat.min_eq_left (show m ≤ W.length by omega)] using hC.drop m (by simp; omega))
        c rfl _ hd ((src_last_of_isWalk G hfC).trans (src_last_of_isWalk G hfW).symm)
        ((hcD.tgt_eq_of_mem_getLast? hd).trans
          (List.isChain_iff_getElem.mp hw.2.1 0 (by simp; omega)))
        hne (fun h : _ = f => hCf (List.mem_append_right _ (h ▸ List.getLast_mem _)))
    cases D with
    | nil => exact absurd hcD.2 (hcW ▸ hW _ (List.getElem_mem _))
    | cons c' D' => exact ⟨c', D', by
      rw [List.take_succ_eq_append_getElem hm, hcW, List.append_assoc, List.singleton_append]⟩

-- The forward implication of the extension property.
private theorem extension_imp (hG : ∀ u v : V, ∃ p, WalkFrom G u v p) {f f' : E} (hff : f' ≠ f)
    (ht : G.tgt f' = G.tgt f) {W : List E} {g : E} (hw' : IsOmnitig G (f :: W ++ [g])) :
    g ≠ f ∧ G.src g = G.tgt ((f :: W).getLast (List.cons_ne_nil f W)) ∧
      (∃ p, WalkFrom G (G.tgt g) (G.tgt f) p ∧ f ∉ p) ∧
      ∀ g', g' ≠ f → G.src g' = G.tgt ((f :: W).getLast (List.cons_ne_nil f W)) →
        (∃ p, WalkFrom G (G.tgt g') (G.tgt f) p ∧ f ∉ p) → g' = g := by
  have hlen : (f :: W ++ [g]).length = W.length + 2 := by simp
  have hx := src_last_of_isWalk G hw'.2.1
  have h1 : G.src ((f :: W ++ [g])[1]'(by omega)) = G.tgt f :=
    (List.isChain_iff_getElem.mp hw'.2.1 0 (by omega)).symm
  have hn : G.src ((f :: W ++ [g])[W.length + 1]'(by omega)) = G.src g := by
    rw [getElem_ext_last]
  obtain ⟨C, hC, hCw, hCf, hCl⟩ := exists_closedPath_sibling G hG hff ht
  have hgC : g ∈ C := by
    have := hw'.getElem_mem_of_isPath 1 (W.length + 1) le_rfl (by omega) (by omega) hC
      (by rw [h1]; exact hCw) hCl (by simpa using hff)
    simpa using this
  have hgf : g ≠ f := fun h => hCf (h ▸ hgC)
  refine ⟨hgf, hx, ?_, ?_⟩
  · obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hgC
    have hCw' : WalkFrom G (G.tgt f) (G.tgt f) (pre ++ g :: post) := hsplit ▸ hCw
    obtain ⟨z, -, hrest⟩ := hCw'.exists_of_append
    exact ⟨post, hrest.2, fun h => hCf (by rw [hsplit]; simp [h])⟩
  · rintro g' hg'f hg'x ⟨P, hP, hPf⟩
    by_contra hne
    by_cases hgP : g ∈ P
    · obtain ⟨P₁, hP₁, hgP₁, hP₁P⟩ := walkFrom_before_first G g hP hgP
      have hcl : WalkFrom G (G.src g) (G.src g) (g' :: P₁) := ⟨hg'x.trans hx.symm, hP₁⟩
      obtain ⟨B, hB, hBlen, hBg, hBf⟩ := hcl.exists_long_closed (by simp) (a := g) (b := f)
        (by simp [List.mem_cons, Ne.symm hne, hgP₁])
        (by simp only [List.mem_cons, not_or]; exact ⟨Ne.symm hg'f, fun h => hPf (hP₁P h)⟩)
        (W.length + 1)
      obtain ⟨pre, hpre, -⟩ := hw'.exists_eq_append_take (W.length + 1) (by omega) (W.length + 1)
        le_rfl B (by rw [hn]; exact hB) (by rw [getElem_ext_last]; exact hBg) hBlen
      apply hBf
      rw [hpre]
      simp
    · have hs : WalkFrom G (G.src g) (G.tgt f) (g' :: P) := ⟨hg'x.trans hx.symm, hP⟩
      have hd : (g' :: P).getLast (List.cons_ne_nil _ _) ∈ (g' :: P).getLast? :=
        List.getLast?_eq_some_getLast _
      have := hw'.eq_getElem_of_mem_getLast? 1 (W.length + 1) le_rfl (by omega) (by omega)
        (g' :: P) (by rw [hn, h1]; exact hs)
        (by rw [getElem_ext_last]; simp [List.mem_cons, Ne.symm hne, hgP]) hd
      have hmem := List.getLast_mem (List.cons_ne_nil g' P)
      rw [this] at hmem
      simp only [Nat.sub_self, getElem_ext_zero] at hmem
      rcases List.mem_cons.mp hmem with h | h
      · exact hg'f h.symm
      · exact hPf h

/-- Let `f :: W` be an omnitig such that no edge of `W` has head `h(f)`, and let `C` be a closed
path from `h(f)` to `h(f)` that avoids `f`, begins with `W ++ [g]` and ends with an edge `f' ≠ f`.
Suppose that every edge `g' ≠ f` that leaves the source of `g`, and from whose head a walk avoiding
`f` leads to `h(f)`, equals `g`. Then, for `k ≤ W.length` and `k < C.length`, no path `p` from the
source of `g` to the source of `C[k]` has a first edge `f₁ ≠ g` and a last edge
`l ≠ (f :: C)[k]`. -/
private theorem no_forbidden_last {f f' g : E} (hff : f' ≠ f) {W : List E}
    (hw : IsOmnitig G (f :: W)) (hW : ∀ e ∈ W, G.tgt e ≠ G.tgt f) {C : List E} (hC : IsPath G C)
    (hCw : WalkFrom G (G.tgt f) (G.tgt f) C) (hCf : f ∉ C) (hCl : f' ∈ C.getLast?)
    (hpre : W ++ [g] <+: C)
    (hU : ∀ g', g' ≠ f → G.src g' = G.src g →
      (∃ p, WalkFrom G (G.tgt g') (G.tgt f) p ∧ f ∉ p) → g' = g)
    {k : ℕ} (hk : k ≤ W.length) (hkC : k < C.length) {p : List E} (hp : IsPath G p) {f₁ l : E}
    (hf₁ : f₁ ∈ p.head?) (hl : l ∈ p.getLast?) (hsrc : G.src f₁ = G.src g)
    (htgt : G.tgt l = G.src C[k]) (hf₁g : f₁ ≠ g)
    (hlne : l ≠ (f :: C)[k]'(Nat.lt_succ_of_lt hkC)) : False := by
  classical
  have hlt : W.length < C.length := Nat.lt_of_succ_le (by simpa using hpre.length_le)
  have hCW : ∀ m (hm : m < W.length), C[m] = W[m] := fun m hm => by
    rw [← hpre.getElem (by simp; omega), List.getElem_append_left hm]
  have hCg : C[W.length] = g := by simp [← hpre.getElem (i := W.length) (by simp)]
  have hC0 : G.src C[0] = G.tgt f := hCw.src_eq_of_mem_head? (by simp [List.head?_eq_getElem?])
  have hCc := List.isChain_iff_getElem.mp hC.2.1
  have hpc := List.isChain_iff_getElem.mp hp.2.1
  have hlast : ∀ q (hq : q < p.length), ¬ q + 1 < p.length → l = p[q] := fun q hq hq' =>
    Option.mem_unique hl (by simp [List.getLast?_eq_getElem?, show p.length - 1 = q by omega])
  have hpw : WalkFrom G (G.src g) (G.src C[k]) p := hp.2.1.walkFrom hp.1
    (fun e he => Option.mem_unique he hf₁ ▸ hsrc) (fun e he => Option.mem_unique he hl ▸ htgt)
  -- Step 1: the path traverses `f`; otherwise it continues along `C` to `h(f)` and avoids `f`.
  have hfp : f ∈ p := by
    by_contra hfp
    obtain ⟨tl, rfl⟩ := List.head?_eq_some_iff.mp hf₁
    refine hf₁g (hU f₁ (fun h => hfp (by simp [h])) hsrc
      ⟨tl ++ C.drop k, hpw.2.append (hCw.drop k hkC), ?_⟩)
    simp only [List.mem_append, not_or]
    exact ⟨fun h => hfp (List.mem_cons_of_mem _ h), fun h => hCf (List.mem_of_mem_drop h)⟩
  -- Step 2: the path ends at a node other than `h(f)`, so `k ≥ 1`.
  obtain _ | m := k
  · exact hp.notMem_of_tgt_eq hl (hC0.symm.trans htgt.symm) (Ne.symm hlne) hfp
  -- Step 3: hence `f` is not the last edge of the path, and the edge after it leaves `h(f)`.
  obtain ⟨n, hn, hnf⟩ := List.mem_iff_getElem.mp hfp
  have hn1 : n + 1 < p.length := by
    by_contra hge
    exact hW W[m] (List.getElem_mem hk)
      (by rw [← hCW m hk, hCc m hkC, ← htgt, hlast n hn hge, hnf])
  -- Step 4: `p[q₀]` is the last edge of the path that leaves the source of some `C[a]`, `a ≤ |W|`.
  let P : ℕ → Prop := fun q => ∃ hq : q < p.length,
    ∃ a, ∃ ha : a ≤ W.length, G.src (C[a]'(by omega)) = G.src p[q]
  have hP : P (n + 1) := ⟨hn1, 0, Nat.zero_le _, by rw [hC0, ← hpc n hn1, hnf]⟩
  obtain ⟨q₀, hnq, ⟨hq₀, a, ha, hasrc⟩, hmax⟩ : ∃ q₀, n + 1 ≤ q₀ ∧ P q₀ ∧ ∀ q, q₀ < q → ¬ P q :=
    ⟨_, Nat.le_findGreatest hn1.le hP, Nat.findGreatest_spec hn1.le hP,
      fun q hq hPq => (Nat.le_findGreatest hPq.1.le hPq).not_gt hq⟩
  have haW : a < W.length := by
    refine lt_of_le_of_ne ha ?_
    rintro rfl
    exact path_src_ne_head G hp hf₁ hq₀ (by omega) (by rw [← hasrc, hCg, hsrc])
  -- The rest of the path starts with an edge other than `C[a]`.
  have hfirst : p[q₀] ≠ C[a] := by
    intro heq
    have hc : G.tgt p[q₀] = G.src C[a + 1] := heq ▸ hCc a (by omega)
    by_cases hq₁ : q₀ + 1 < p.length
    · exact hmax (q₀ + 1) (by omega) ⟨hq₁, a + 1, haW, hc.symm.trans (hpc q₀ hq₁)⟩
    · have hlq := hlast q₀ hq₀ hq₁
      obtain rfl : a = m := Nat.succ_injective
        (path_src_inj G hC (by omega) hkC (hc.symm.trans (hlq ▸ htgt)))
      exact hlne (hlq.trans heq)
  have hhead : p[q₀] ∈ (p.drop q₀).head? := by simp [List.head?_drop]
  have hdlast : l ∈ (p.drop q₀).getLast? := by
    simpa [List.getLast?_drop, Nat.not_le.mpr hq₀] using hl
  rcases Nat.lt_or_ge a (m + 1) with ham | ham
  · -- Step 5a: the forward case contradicts the omnitig `f :: W` at `(1, a + 1)`.
    have havoid : C[a] ∉ p.drop q₀ ++ C.drop (m + 1) := by
      intro hmem
      rcases List.mem_append.mp hmem with h | h
      all_goals
        obtain ⟨r, hr, hre⟩ := List.mem_iff_getElem.mp h
        rw [List.getElem_drop] at hre
      · rcases Nat.eq_zero_or_pos r with rfl | hpos
        · exact hfirst hre
        · exact hmax (q₀ + r) (by omega) ⟨by simp at hr; omega, a, ha, by rw [hre]⟩
      · have := path_src_inj G hC _ _ (congrArg G.src hre)
        omega
    have := hw.eq_getElem_of_mem_getLast? 1 (a + 1) le_rfl (by omega) (by simp; omega) _
      (by simpa [← hCW, hasrc, hC0] using (hpw.drop q₀ hq₀).append (hCw.drop (m + 1) hkC))
      (by simpa [← hCW a haW] using havoid) (d := f')
      (by simpa [List.getLast?_append, List.getLast?_drop, Nat.not_le.mpr hkC] using .inl hCl)
    exact hff this
  · -- Step 5b: the backward case is a forbidden path of `f :: W` at `(m + 2, a + 1)`.
    exact hw.2.2 (m + 2) (a + 1) (by omega) (by omega) (by simp; omega) _ (hp.drop q₀ hq₀) _ hhead
      l hdlast (by simpa [← hCW a haW] using hasrc.symm) (by simpa [← hCW] using htgt)
      (by simpa [← hCW a haW] using hfirst) (by simpa [← hCW m hk] using hlne)

/-- The reverse implication of the extension property. Suppose that every node reaches every node
by a walk, that `f' ≠ f` has the same head `h(f)` as `f`, that `f :: W` is an omnitig, and that no
edge of `W` has head `h(f)`. If every edge `g' ≠ f` that leaves the last node of `f :: W`, and from
whose head a walk avoiding `f` leads to `h(f)`, equals `g`, then `f :: W ++ [g]` is an omnitig.
Such an edge `g'` exists, namely the one after `W` in a closed path that avoids `f`, so `g` has
these properties itself. -/
private theorem extension_of (hG : ∀ u v : V, ∃ p, WalkFrom G u v p) {f f' : E} (hff : f' ≠ f)
    (ht : G.tgt f' = G.tgt f) {W : List E} (hw : IsOmnitig G (f :: W))
    (hW : ∀ e ∈ W, G.tgt e ≠ G.tgt f) {g : E}
    (hU : ∀ g', g' ≠ f → G.src g' = G.tgt ((f :: W).getLast (List.cons_ne_nil f W)) →
      (∃ p, WalkFrom G (G.tgt g') (G.tgt f) p ∧ f ∉ p) → g' = g) :
    IsOmnitig G (f :: W ++ [g]) := by
  obtain ⟨C, hC, hCw, hCf, hCl⟩ := exists_closedPath_sibling G hG hff ht
  obtain ⟨c, D, rfl⟩ := omnitig_tail_prefix G hw hW hC hCw hCf
  have hfC : IsWalk G (f :: W ++ c :: D) :=
    WalkFrom.isWalk (u := G.src f) (v := G.tgt f) ⟨rfl, hCw⟩
  have hcx := src_last_of_isWalk G hfC
  obtain ⟨z, -, hcD⟩ := hCw.exists_of_append
  obtain rfl := hU c (fun h => hCf (by simp [h])) hcx ⟨D, hcD.2, fun h => hCf (by simp [h])⟩
  have hpre : f :: W ++ [c] <+: f :: W ++ c :: D := ⟨D, by simp⟩
  refine ⟨by simp, hfC.prefix hpre, ?_⟩
  intro i j hi hij hj p hp f₁ hf₁ l hl hsrc htgt hf₁ne hlne
  rcases Nat.lt_or_ge j (W.length + 1) with hjlt | hjge
  · have hjw : j < (f :: W).length := by simp; omega
    have hiw : i < (f :: W).length := by simp; omega
    have him : i - 1 < (f :: W).length := by simp; omega
    exact hw.2.2 i j hi hij hjw p hp f₁ hf₁ l hl
      (by rwa [List.getElem_append_left hjw] at hsrc)
      (by rwa [List.getElem_append_left hiw] at htgt)
      (by rwa [List.getElem_append_left hjw] at hf₁ne)
      (by rwa [List.getElem_append_left him] at hlne)
  · obtain rfl : j = W.length + 1 := by simp at hj; omega
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [getElem_ext_last] at hsrc hf₁ne
    rw [hpre.getElem] at htgt hlne
    exact no_forbidden_last G hff hw hW hC hCw hCf hCl ⟨D, by simp⟩ (hcx ▸ hU) (by omega)
      (by simp; omega) hp hf₁ hl hsrc htgt hf₁ne hlne

-- A walk avoiding `f` exists exactly when the endpoints coincide or a path avoiding `f` joins
-- them.
theorem exists_walk_avoiding_iff {f : E} {u v : V} :
    (∃ p, WalkFrom G u v p ∧ f ∉ p) ↔ u = v ∨ ∃ p, IsPath G p ∧ WalkFrom G u v p ∧ f ∉ p := by
  constructor
  · rintro ⟨p, hp, hpf⟩
    obtain ⟨q, hq, hqf, hqn, hqu⟩ := hp.exists_simple hpf
    by_cases hne : q = []
    · subst hne
      exact Or.inl hq
    · refine Or.inr ⟨q, ⟨hne, hq.isWalk, hqn, ?_⟩, hq, hqf⟩
      intro e he hmem
      rw [hq.src_eq_of_mem_head? he] at hmem
      exact hqu (List.mem_of_mem_dropLast hmem)
  · rintro (rfl | ⟨p, -, hp, hpf⟩)
    · exact ⟨[], rfl, by simp⟩
    · exact ⟨p, hp, hpf⟩

open Cslib.Algorithms.Lean

-- The reachability queries of one extension step: one tick per arc of `out`, returning the arcs
-- whose head the oracle `reach` accepts.
def extensionQueries (G : Multigraph V E) (reach : V → Bool) : List E → TimeM ℕ (List E)
  | [] => pure []
  | g :: gs => do
    TimeM.tick 1
    let rest ← extensionQueries G reach gs
    pure (if reach (G.tgt g) then g :: rest else rest)

/-- **Omnitig extension step with a reachability oracle.** A computation in Cslib's cost monad
`TimeM` that queries the oracle `reach` once for the head of each entry of the list `out`, at a
cost of one tick per query and no other cost, and returns `some g` when exactly one entry of `out`
has a successful query and that entry is `g`, and `none` otherwise.

Source: M. Cairo, R. Rizzi, A. I. Tomescu and E. C. Zirondelli, *Genome assembly, from practice
to theory: safe, complete and linear-time*, arXiv:2002.10498v3, the function `RightExtension` of
Algorithm 1 and Algorithm 4 (`IsOmnitigRightExtension`). Their candidates are all the arcs that
leave the end of the omnitig, including its first arc `f` when `f` leaves that end; here the
candidates are the entries of `out`. -/
def extensionStep (G : Multigraph V E) (reach : V → Bool) (out : List E) :
    TimeM ℕ (Option E) := do
  let S ← extensionQueries G reach out
  pure (if S.length = 1 then S.head? else none)

theorem extensionQueries_time (reach : V → Bool) (out : List E) :
    (extensionQueries G reach out).time = out.length := by
  induction out with
  | nil => rfl
  | cons g gs ih =>
    simp only [extensionQueries, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ih,
      List.length_cons]
    omega

theorem extensionQueries_ret (reach : V → Bool) (out : List E) :
    (extensionQueries G reach out).ret = out.filter (fun g => reach (G.tgt g)) := by
  induction out with
  | nil => rfl
  | cons g gs ih =>
    simp only [extensionQueries, TimeM.ret_bind, TimeM.ret_pure, ih, List.filter_cons]

theorem extensionStep_time (reach : V → Bool) (out : List E) :
    (extensionStep G reach out).time = out.length := by
  simp [extensionStep, extensionQueries_time]

private theorem ite_head?_eq_some {S : List E} {g : E} :
    (if S.length = 1 then S.head? else none) = some g ↔ S = [g] := by
  match S with
  | [] => simp
  | [a] => simp
  | a :: b :: rest => simp

/-- **Extension property of omnitigs.** Let `G` be a multigraph in which every node reaches
every node by a walk, let `f` be a join arc (some arc `f' ≠ f` has the same head `h(f)`), let
`f :: W` (the walk `fW`) be an omnitig, and let `x` be the head of the last arc of `fW`. Say that an
arc `g` reaches back when a walk of `G` that avoids `f`, that is a walk of `G ∖ f`, leads from the
head of `g` to `h(f)`; the walk may be empty. Call `g` the unique candidate when `g ≠ f`, `g`
leaves `x`, `g` reaches back, and every arc `g' ≠ f` that leaves `x` and reaches back equals `g`.
Then:

1. (a) for every arc `g`, if `fWg` is an omnitig, then `g` is the unique candidate; (b) if no arc
   of `W` has head `h(f)`, then `fWg` is an omnitig for the unique candidate `g`, if there is one;
2. at most one arc `g` makes `fWg` an omnitig;
3. for every duplicate-free list `out` whose members are exactly the arcs `e ≠ f` leaving `x`,
   and every oracle `reach` that accepts a node `v` exactly when a walk of `G` avoiding `f` leads
   from `v` to `h(f)`, the step `extensionStep G reach out` costs `out.length` oracle queries,
   one per candidate arc, and, if no arc of `W` has head `h(f)`, it returns `some g` exactly when
   `fWg` is an omnitig.

The source states the equivalence of (1a) and (1b) for every omnitig `fW`, with `g` ranging over
all arcs. Both changes are needed: in the multigraph with one node and two loops `a = f` and `b`,
for `W = []` the walk `[a, b]` is an omnitig although `a` also leaves `x` and reaches back, and
for `W = [b]` the walk `[a, b, b]` is not an omnitig although `b` is the unique candidate.

Source: M. Cairo, R. Rizzi, A. I. Tomescu and E. C. Zirondelli, *Genome assembly, from practice
to theory: safe, complete and linear-time*, ICALP 2021; arXiv:2002.10498v3, Theorem 6 (Extension
Property) and its proof in Section 5. -/
theorem isOmnitig_extension_property (hG : ∀ u v : V, ∃ p, WalkFrom G u v p) {f : E}
    (hf : ∃ f', f' ≠ f ∧ G.tgt f' = G.tgt f) {W : List E} (hw : IsOmnitig G (f :: W)) :
    (∀ g, IsOmnitig G (f :: W ++ [g]) →
      g ≠ f ∧ G.src g = G.tgt ((f :: W).getLast (List.cons_ne_nil f W)) ∧
        (∃ p, WalkFrom G (G.tgt g) (G.tgt f) p ∧ f ∉ p) ∧
        ∀ g', g' ≠ f → G.src g' = G.tgt ((f :: W).getLast (List.cons_ne_nil f W)) →
          (∃ p, WalkFrom G (G.tgt g') (G.tgt f) p ∧ f ∉ p) → g' = g) ∧
    ((∀ e ∈ W, G.tgt e ≠ G.tgt f) → ∀ g,
      (g ≠ f ∧ G.src g = G.tgt ((f :: W).getLast (List.cons_ne_nil f W)) ∧
        (∃ p, WalkFrom G (G.tgt g) (G.tgt f) p ∧ f ∉ p) ∧
        ∀ g', g' ≠ f → G.src g' = G.tgt ((f :: W).getLast (List.cons_ne_nil f W)) →
          (∃ p, WalkFrom G (G.tgt g') (G.tgt f) p ∧ f ∉ p) → g' = g) →
      IsOmnitig G (f :: W ++ [g])) ∧
    (∀ g₁ g₂, IsOmnitig G (f :: W ++ [g₁]) → IsOmnitig G (f :: W ++ [g₂]) → g₁ = g₂) ∧
    ∀ out : List E, out.Nodup →
      (∀ e, e ∈ out ↔ e ≠ f ∧ G.src e = G.tgt ((f :: W).getLast (List.cons_ne_nil f W))) →
      ∀ reach : V → Bool, (∀ v, reach v = true ↔ ∃ p, WalkFrom G v (G.tgt f) p ∧ f ∉ p) →
        (extensionStep G reach out).time = out.length ∧
        ((∀ e ∈ W, G.tgt e ≠ G.tgt f) → ∀ g,
          ((extensionStep G reach out).ret = some g ↔ IsOmnitig G (f :: W ++ [g]))) := by
  obtain ⟨f', hff, ht⟩ := hf
  have hfwd := fun g (h : IsOmnitig G (f :: W ++ [g])) => extension_imp G hG hff ht h
  refine ⟨hfwd, fun hW g ⟨_, _, _, hU⟩ => extension_of G hG hff ht hw hW hU, fun g₁ g₂ h₁ h₂ => ?_,
    fun out hnd hout reach hreach => ⟨extensionStep_time G reach out, fun hW g => ?_⟩⟩
  · obtain ⟨-, -, -, hU₁⟩ := hfwd g₁ h₁
    obtain ⟨hg₂f, hg₂x, hR₂, -⟩ := hfwd g₂ h₂
    exact (hU₁ g₂ hg₂f hg₂x hR₂).symm
  · simp only [extensionStep, TimeM.ret_bind, TimeM.ret_pure, extensionQueries_ret]
    rw [ite_head?_eq_some, ← List.perm_singleton,
      List.perm_ext_iff_of_nodup (hnd.filter _) (List.nodup_singleton g)]
    simp only [List.mem_filter, List.mem_singleton, hout, hreach]
    constructor
    · exact fun h => extension_of G hG hff ht hw hW
        fun g' hg'f hg'x hR => (h g').mp ⟨⟨hg'f, hg'x⟩, hR⟩
    · intro h g'
      obtain ⟨hgf, hgx, hR, hU⟩ := hfwd g h
      exact ⟨fun h' => hU g' h'.1.1 h'.1.2 h'.2, fun h' => h' ▸ ⟨⟨hgf, hgx⟩, hR⟩⟩

end Cslib.Bioinformatics.Assembly.Omnitig
