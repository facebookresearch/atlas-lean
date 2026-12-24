/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.Fagin.SentenceBasic
public import CSLibExt.Complexity.KeyTheorems.Fagin.SentenceSpec

/-!
# Semantics of the tableau sentence: the rows

Evaluation of the row constraints of `Sentence.Data.tableau` (functionality, steps, acceptance)
under the standard interpretation, as statements about the relations on lists of vertices, and
the step constraint `Data.StepD` they give for the tableau read off the relations.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin

namespace Sentence

open NFO Arith Data


variable {n : ℕ} (D : Data) (S : ℕ → List (Fin n) → Prop)

/-- **Size assumptions on the number of vertices.** For tableau data $D$ and $n$ vertices:
$n \ge 2$, $k_1 \ge 1$, $k_2 \ge 3$ and the window depth is below $n$. -/
structure Large : Prop where
  two_le : 2 ≤ n
  k1_pos : 1 ≤ D.k1
  k2_ge : 3 ≤ D.k2
  d_lt : D.d < n

/-- **Well-formed tableau data.** For every situation below $N$: its label/state and next
label/state codes are below $A_0$, its window codes and pushed symbols below $g$, and its numbers of
pushed symbols at most the window depth; moreover $g > 0$, the initial and accepting codes are below
$A_0$, the codes of the accept symbol, of the bits, of the separator and of the certificate bits are
below $g$, the two certificate-bit codes are nonzero and distinct, and the input and output stack
numbers are below $K$. -/
structure WF : Prop where
  la_lt : ∀ i < D.N, D.la i < D.A0
  wa_lt : ∀ i < D.N, ∀ s < D.KK, ∀ r < D.d, D.wa i s r < D.g
  na_lt : ∀ i < D.N, D.na i < D.A0
  pl_le : ∀ i < D.N, ∀ s < D.KK, D.pl i s ≤ D.d
  pu_lt : ∀ i < D.N, ∀ s < D.KK, ∀ r < D.pl i s, D.pu i s r < D.g
  g_pos : 0 < D.g
  uInit_lt : D.uInit < D.A0
  uAcc_lt : D.uAcc < D.A0
  cAcc_lt : D.cAcc < D.g
  cBit_lt : ∀ b, D.cBit b < D.g
  cSep_lt : D.cSep < D.g
  cY_lt : ∀ b, D.cY b < D.g
  cY_pos : ∀ b, 0 < D.cY b
  cY_ne : D.cY false ≠ D.cY true
  sIn_lt : D.sIn < D.KK
  sOut_lt : D.sOut < D.KK

/-- **Functional tableau relations.** Every time step has exactly one label/state code below $A_0$,
and every stack has exactly one symbol code below $g$ at every time step and depth. -/
def FunOK : Prop :=
  (∀ v : List (Fin n), v.length = D.k1 → (∃ u < D.A0, S (labS u) v) ∧
    ∀ u < D.A0, ∀ u' < D.A0, u < u' → ¬ (S (labS u) v ∧ S (labS u') v)) ∧
  (∀ v w : List (Fin n), v.length = D.k1 → w.length = D.k2 → ∀ s < D.KK,
    (∃ c < D.g, S (D.cellS s c) (v ++ w)) ∧
    ∀ c < D.g, ∀ c' < D.g, c < c' → ¬ (S (D.cellS s c) (v ++ w) ∧ S (D.cellS s c') (v ++ w)))

/-- **A situation holds at a time step.** For a list $v$ of vertices and a situation $i$: the
label/state relation of $i$ holds of $v$, and for every stack $s$ and depth $r$ below the window
depth the cell relation of $s$ and the window code of $i$ holds of $v$ and the tuple of $r$. -/
def SitHoldsS (v : List (Fin n)) (i : ℕ) : Prop :=
  S (labS (D.la i)) v ∧ ∀ s < D.KK, ∀ r < D.d, S (D.cellS s (D.wa i s r)) (v ++ tup n D.k2 r)

/-- **Row update of a stack at a depth.** For time steps $v$, $v'$, a situation $i$, a stack $s$ and
a depth $w$ (lists of vertices): the cell of $v'$ at $w$ holds the pushed symbol $r$ of $i$ when $w$
has value $r$ below the number of pushed symbols; it holds every code $c$ that the cell of $v$ holds
at a depth of value $\mu + c_i$ when $w$ has value $\mu + p_i$, where $p_i$ and $c_i$ are the
numbers of symbols that $i$ pushes on and consumes from $s$; and it holds the empty code when $w$ is
at least the number of pushed symbols but no such shifted depth exists. -/
def UpdS (v v' : List (Fin n)) (i s : ℕ) (w : List (Fin n)) : Prop :=
  (∀ r < D.pl i s, tval n w = r → S (D.cellS s (D.pu i s r)) (v' ++ w)) ∧
  (∀ m m0 : List (Fin n), m.length = D.k2 → m0.length = D.k2 →
    tval n w = tval n m + D.pl i s → tval n m0 = tval n m + D.cn i s →
    ∀ c < D.g, S (D.cellS s c) (v ++ m0) → S (D.cellS s c) (v' ++ w)) ∧
  ((∃ m : List (Fin n), m.length = D.k2 ∧ tval n w = tval n m + D.pl i s) →
    ¬ (∃ m m0 : List (Fin n), m.length = D.k2 ∧ m0.length = D.k2 ∧
      tval n w = tval n m + D.pl i s ∧ tval n m0 = tval n m + D.cn i s) →
    S (D.cellS s 0) (v' ++ w))

/-- **The row after a situation.** For time steps $v$, $v'$ and a situation $i$: the label/state
relation of the next label of $i$ holds of $v'$ and every stack is updated by $i$ at every depth. -/
def SitNextS (v v' : List (Fin n)) (i : ℕ) : Prop :=
  S (labS (D.na i)) v' ∧ ∀ s < D.KK, ∀ w : List (Fin n), w.length = D.k2 → UpdS D S v v' i s w

/-- **Steps of the tableau relations.** For all time steps $v$ and $v'$ (lists of $k_1$ vertices)
whose base-$n$ values satisfy $\mathrm{value}(v') = \mathrm{value}(v) + 1$, and every situation
$i$ that holds at $v$, the row at $v'$ follows from $i$. -/
def StepRowsS : Prop :=
  ∀ v v' : List (Fin n), v.length = D.k1 → v'.length = D.k1 → tval n v' = tval n v + 1 →
    ∀ i < D.N, SitHoldsS D S v i → SitNextS D S v v' i

/-- **Acceptance in the last row.** At the time step of value $n^{k_1} - 1$, the accepting
label/state relation holds and the cell of the output stack at depth zero holds the code of the
accept symbol. -/
def AccRowS : Prop :=
  ∀ v : List (Fin n), v.length = D.k1 → tval n v + 1 = n ^ D.k1 →
    S (labS D.uAcc) v ∧ ∀ w : List (Fin n), w.length = D.k2 → tval n w = 0 →
      S (D.cellS D.sOut D.cAcc) (v ++ w)

open Classical in
/-- **Label/state code read off the relations.** At time $t$, the least $u < A_0$ whose label/state
relation holds of the tuple of $t$, and $0$ if there is none. -/
noncomputable def labF (t : ℕ) : ℕ :=
  if h : ∃ u, u < D.A0 ∧ S (labS u) (tup n D.k1 t) then Nat.find h else 0

open Classical in
/-- **Symbol code read off the relations.** At time $t$, stack $s$ and depth $j$, the least $c < g$
whose cell relation for $s$ holds of the concatenation of the tuples of $t$ and $j$, and $0$ if
there is none. -/
noncomputable def cellF (t s j : ℕ) : ℕ :=
  if h : ∃ c, c < D.g ∧ S (D.cellS s c) (tup n D.k1 t ++ tup n D.k2 j) then Nat.find h else 0

variable {D S}

theorem labF_spec (hF : FunOK D S) {t : ℕ} (ht : t < n ^ D.k1) :
    labF D S t < D.A0 ∧ S (labS (labF D S t)) (tup n D.k1 t) := by
  classical
  obtain ⟨u, hu, h⟩ := (hF.1 _ (length_tup ht)).1
  have h' : ∃ u, u < D.A0 ∧ S (labS u) (tup n D.k1 t) := ⟨u, hu, h⟩
  simp only [labF, h', ↓reduceDIte]
  exact Nat.find_spec h'

theorem labF_eq (hF : FunOK D S) {t : ℕ} (ht : t < n ^ D.k1) {u : ℕ} (hu : u < D.A0)
    (h : S (labS u) (tup n D.k1 t)) : labF D S t = u := by
  obtain ⟨h1, h2⟩ := labF_spec hF ht
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact (hF.1 _ (length_tup ht)).2 _ h1 _ hu hlt ⟨h2, h⟩
  · exact (hF.1 _ (length_tup ht)).2 _ hu _ h1 hlt ⟨h, h2⟩

theorem cellF_spec (hF : FunOK D S) {t s j : ℕ} (ht : t < n ^ D.k1) (hs : s < D.KK)
    (hj : j < n ^ D.k2) :
    cellF D S t s j < D.g ∧ S (D.cellS s (cellF D S t s j)) (tup n D.k1 t ++ tup n D.k2 j) := by
  classical
  obtain ⟨c, hc, h⟩ := (hF.2 _ _ (length_tup ht) (length_tup hj) s hs).1
  have h' : ∃ c, c < D.g ∧ S (D.cellS s c) (tup n D.k1 t ++ tup n D.k2 j) := ⟨c, hc, h⟩
  simp only [cellF, h', ↓reduceDIte]
  exact Nat.find_spec h'

theorem cellF_eq (hF : FunOK D S) {t s j : ℕ} (ht : t < n ^ D.k1) (hs : s < D.KK)
    (hj : j < n ^ D.k2) {c : ℕ} (hc : c < D.g)
    (h : S (D.cellS s c) (tup n D.k1 t ++ tup n D.k2 j)) : cellF D S t s j = c := by
  obtain ⟨h1, h2⟩ := cellF_spec hF ht hs hj
  by_contra hne
  have hu := (hF.2 _ _ (length_tup ht) (length_tup hj) s hs).2
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hu _ h1 _ hc hlt ⟨h2, h⟩
  · exact hu _ hc _ h1 hlt ⟨h, h2⟩

theorem lt_pow_of_lt {m c : ℕ} (hL : Large D (n := n)) (hm : 1 ≤ m) (hc : c < n) : c < n ^ m :=
  lt_of_lt_of_le hc (by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ m := Nat.pow_le_pow_right (by have := hL.two_le; omega) hm)

theorem eval_functional (ρ : ℕ → Fin n) : Eval S D.functional ρ ↔ FunOK D S := by
  simp only [Data.functional, Data.τ, Data.ι, Data.nb, Eval]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun v hv => ?_, fun v w hv hw s hs => ?_⟩
    · have := (eval_alls_blk _ _ _ _).1 h1 v hv
      rwa [eval_exactlyOne, map_blk_upds_self _ _ _ hv] at this
    · have := (eval_alls_blk _ _ _ _).1 ((eval_alls_blk _ _ _ _).1 h2 v hv) w hw
      rw [eval_conj] at this
      have := this _ (List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩)
      rwa [eval_exactlyOne, List.map_append, map_blk_upds_out _ _ (by omega),
        map_blk_upds_self _ _ _ hv, map_blk_upds_self _ _ _ hw] at this
  · rintro ⟨h1, h2⟩
    refine ⟨(eval_alls_blk _ _ _ _).2 fun v hv => ?_,
      (eval_alls_blk _ _ _ _).2 fun v hv => (eval_alls_blk _ _ _ _).2 fun w hw => ?_⟩
    · rw [eval_exactlyOne, map_blk_upds_self _ _ _ hv]; exact h1 v hv
    · rw [eval_conj]
      intro φ hφ
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hφ
      rw [eval_exactlyOne, List.map_append, map_blk_upds_out _ _ (by omega),
        map_blk_upds_self _ _ _ hv, map_blk_upds_self _ _ _ hw]
      exact h2 v w hv hw s (List.mem_range.1 hs)


/-! ### Evaluation of the step and acceptance constraints -/

theorem fr_eq : D.fr = 2 * D.k1 + 16 * D.k2 + 8 := by simp [Data.fr, Data.vb]

theorem eval_sitHolds (hS : Std D S) (hL : Large D (n := n)) (i : ℕ) (ρ : ℕ → Fin n) :
    Eval S (D.sitHolds i) ρ ↔ SitHoldsS D S ((blk 0 D.k1).map ρ) i := by
  have hk2 : 0 < D.k2 := by have := hL.k2_ge; omega
  have hfr := fr_eq (D := D)
  unfold Data.sitHolds SitHoldsS
  simp only [Data.τ, Data.ι, Data.nb]
  rw [Eval, eval_conj]
  apply and_congr_right
  intro _
  have key : ∀ s r, r < D.d → (Eval S (alls (blk (2 * D.k1 + 0 * D.k2) D.k2)
      (imp (tConst ltS r (blk (2 * D.k1 + 0 * D.k2) D.k2) D.fr)
        (D.cellAt s (D.wa i s r) (blk 0 D.k1) (blk (2 * D.k1 + 0 * D.k2) D.k2)))) ρ ↔
      S (D.cellS s (D.wa i s r)) ((blk 0 D.k1).map ρ ++ tup n D.k2 r)) := by
    intro s r hr
    have hrn : r < n := lt_trans hr hL.d_lt
    have hr' : r < n ^ D.k2 := lt_pow_of_lt hL (by omega) hrn
    have hl := length_tup hr'
    rw [eval_alls_blk]
    constructor
    · intro h
      have h1 := h _ hl
      rw [eval_imp, eval_tConst hS.lt hrn (names_blk (by omega)) (blk_ne_nil hk2),
        eval_cellAt] at h1
      simp (disch := omega) only [map_blk_upds_out, map_blk_upds_self] at h1
      exact h1 (tval_tup hr')
    · intro h w hw
      rw [eval_imp, eval_tConst hS.lt hrn (names_blk (by omega)) (blk_ne_nil hk2), eval_cellAt]
      simp (disch := omega) only [map_blk_upds_out, map_blk_upds_self]
      intro hwr
      rw [← tup_tval hw, hwr]
      exact h
  constructor
  · intro h s hs r hr
    exact (key s r hr).1 (h _ (List.mem_flatMap.2 ⟨s, List.mem_range.2 hs,
      List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩⟩))
  · intro h φ hφ
    obtain ⟨s, hs, hφ⟩ := List.mem_flatMap.1 hφ
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hφ
    exact (key s r (List.mem_range.1 hr)).2 (h s (List.mem_range.1 hs) r (List.mem_range.1 hr))

theorem eval_upd (hS : Std D S) (hL : Large D (n := n)) (hW : WF D) {i s : ℕ} (hi : i < D.N)
    (hs : s < D.KK) (ρ : ℕ → Fin n) :
    Eval S (D.upd i s) ρ ↔ UpdS D S ((blk 0 D.k1).map ρ) ((blk D.k1 D.k1).map ρ) i s
      ((blk (2 * D.k1 + 0 * D.k2) D.k2).map ρ) := by
  have hk2 : 0 < D.k2 := by have := hL.k2_ge; omega
  have hfr := fr_eq (D := D)
  unfold Data.upd UpdS
  simp only [Data.τ, Data.τ', Data.ι, Data.ι₀, Data.μ, Data.nb]
  simp only [eval_conj, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine and_congr ?_ (and_congr ?_ ?_)
  · -- pushed symbols
    constructor
    · intro h r hr hw
      have hrn : r < n := lt_of_lt_of_le hr (le_trans (hW.pl_le i hi s hs) hL.d_lt.le)
      have := h _ (List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩)
      rw [eval_imp, eval_tConst hS.lt hrn (names_blk (by omega)) (blk_ne_nil hk2), eval_cellAt]
        at this
      exact this hw
    · intro h φ hφ
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hφ
      have hr := List.mem_range.1 hr
      have hrn : r < n := lt_of_lt_of_le hr (le_trans (hW.pl_le i hi s hs) hL.d_lt.le)
      rw [eval_imp, eval_tConst hS.lt hrn (names_blk (by omega)) (blk_ne_nil hk2), eval_cellAt]
      exact h r hr
  · -- shifted cells
    rw [eval_alls_blk]
    constructor
    · intro h m m0 hm hm0 hw hm0v c hc hcell
      have h1 := (eval_alls_blk _ _ _ _).1 (h m hm) m0 hm0
      rw [eval_imp, Eval, eval_tAddConst hS.lt _ (names_blk2 (by omega) (by omega) (by omega))
        (by simp), eval_tAddConst hS.lt _ (names_blk2 (by omega) (by omega) (by omega))
        (by simp), eval_conj] at h1
      simp (disch := omega) only [map_blk_upds_out, map_blk_upds_self] at h1
      have h2 := h1 ⟨hw, hm0v⟩ _ (List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩)
      rw [eval_imp, eval_cellAt, eval_cellAt] at h2
      simp (disch := omega) only [map_blk_upds_out, map_blk_upds_self] at h2
      exact h2 hcell
    · intro h m hm
      rw [eval_alls_blk]
      intro m0 hm0
      rw [eval_imp, Eval, eval_tAddConst hS.lt _ (names_blk2 (by omega) (by omega) (by omega))
        (by simp), eval_tAddConst hS.lt _ (names_blk2 (by omega) (by omega) (by omega))
        (by simp), eval_conj]
      simp (disch := omega) only [map_blk_upds_out, map_blk_upds_self]
      rintro ⟨hw, hm0v⟩ φ hφ
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hφ
      rw [eval_imp, eval_cellAt, eval_cellAt]
      simp (disch := omega) only [map_blk_upds_out, map_blk_upds_self]
      exact h m m0 hm hm0 hw hm0v c (List.mem_range.1 hc)
  · -- empty cells past the old row
    rw [eval_imp, Eval, Eval, eval_exs_blk, eval_exs_blk, eval_cellAt]
    have e1 : ∀ m : List (Fin n), m.length = D.k2 →
        (Eval S (tAddConst ltS (D.pl i s) (blk (2 * D.k1 + 2 * D.k2) D.k2)
          (blk (2 * D.k1 + 0 * D.k2) D.k2) D.fr) (upds ρ (blk (2 * D.k1 + 2 * D.k2) D.k2) m) ↔
        tval n ((blk (2 * D.k1 + 0 * D.k2) D.k2).map ρ) = tval n m + D.pl i s) := by
      intro m hm
      rw [eval_tAddConst hS.lt _ (names_blk2 (by omega) (by omega) (by omega)) (by simp)]
      simp (disch := omega) only [map_blk_upds_out, map_blk_upds_self]
    have e2 : ∀ m m0 : List (Fin n), m.length = D.k2 → m0.length = D.k2 →
        (Eval S ((tAddConst ltS (D.pl i s) (blk (2 * D.k1 + 2 * D.k2) D.k2)
          (blk (2 * D.k1 + 0 * D.k2) D.k2) D.fr).and
          (tAddConst ltS (D.cn i s) (blk (2 * D.k1 + 2 * D.k2) D.k2)
          (blk (2 * D.k1 + 3 * D.k2) D.k2) D.fr))
          (upds (upds ρ (blk (2 * D.k1 + 2 * D.k2) D.k2) m) (blk (2 * D.k1 + 3 * D.k2) D.k2) m0) ↔
        (tval n ((blk (2 * D.k1 + 0 * D.k2) D.k2).map ρ) = tval n m + D.pl i s ∧
          tval n m0 = tval n m + D.cn i s)) := by
      intro m m0 hm hm0
      rw [Eval, eval_tAddConst hS.lt _ (names_blk2 (by omega) (by omega) (by omega)) (by simp),
        eval_tAddConst hS.lt _ (names_blk2 (by omega) (by omega) (by omega)) (by simp)]
      simp (disch := omega) only [map_blk_upds_out, map_blk_upds_self]
    constructor
    · rintro h ⟨m, hm, hmv⟩ hne
      apply h
      refine ⟨⟨m, hm, (e1 m hm).2 hmv⟩, ?_⟩
      rintro ⟨m', hm', h'⟩
      obtain ⟨m0, hm0, h''⟩ := (eval_exs_blk _ _ _ _).1 h'
      exact hne ⟨m', m0, hm', hm0, (e2 m' m0 hm' hm0).1 h''⟩
    · rintro h ⟨⟨m, hm, hmv⟩, hne⟩
      refine h ⟨m, hm, (e1 m hm).1 hmv⟩ ?_
      rintro ⟨m', m0, hm', hm0, h1, h2⟩
      exact hne ⟨m', hm', (eval_exs_blk _ _ _ _).2 ⟨m0, hm0, (e2 m' m0 hm' hm0).2 ⟨h1, h2⟩⟩⟩


theorem eval_sitNext (hS : Std D S) (hL : Large D (n := n)) (hW : WF D) {i : ℕ} (hi : i < D.N)
    (ρ : ℕ → Fin n) :
    Eval S (D.sitNext i) ρ ↔ SitNextS D S ((blk 0 D.k1).map ρ) ((blk D.k1 D.k1).map ρ) i := by
  unfold Data.sitNext SitNextS
  simp only [Data.τ', Data.ι, Data.nb]
  rw [Eval, eval_conj]
  apply and_congr Iff.rfl
  constructor
  · intro h s hs w hw
    have h1 := (eval_alls_blk _ _ _ _).1 (h _ (List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩)) w hw
    rw [eval_upd hS hL hW hi hs] at h1
    simp (disch := omega) only [map_blk_upds_out, map_blk_upds_self] at h1
    exact h1
  · intro h φ hφ
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hφ
    rw [eval_alls_blk]
    intro w hw
    rw [eval_upd hS hL hW hi (List.mem_range.1 hs)]
    simp (disch := omega) only [map_blk_upds_out, map_blk_upds_self]
    exact h s (List.mem_range.1 hs) w hw

theorem eval_stepRows (hS : Std D S) (hL : Large D (n := n)) (hW : WF D) (ρ : ℕ → Fin n) :
    Eval S D.stepRows ρ ↔ StepRowsS D S := by
  have hfr := fr_eq (D := D)
  unfold Data.stepRows StepRowsS
  simp only [Data.τ, Data.τ']
  rw [eval_alls_blk]
  constructor
  · intro h v v' hv hv' hsucc i hi hhold
    have h1 := (eval_alls_blk _ _ _ _).1 (h v hv) v' hv'
    rw [eval_imp, eval_tSucc hS.lt (names_blk2 (by omega) (by omega) (by omega)) (by simp),
      eval_conj] at h1
    simp (disch := omega) only [map_blk_upds_out, map_blk_upds_self] at h1
    have h2 := h1 hsucc _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
    rw [eval_imp, eval_sitHolds hS hL, eval_sitNext hS hL hW hi] at h2
    simp (disch := omega) only [map_blk_upds_out, map_blk_upds_self] at h2
    exact h2 hhold
  · intro h v hv
    rw [eval_alls_blk]
    intro v' hv'
    rw [eval_imp, eval_tSucc hS.lt (names_blk2 (by omega) (by omega) (by omega)) (by simp),
      eval_conj]
    simp (disch := omega) only [map_blk_upds_out, map_blk_upds_self]
    intro hsucc φ hφ
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hφ
    rw [eval_imp, eval_sitHolds hS hL, eval_sitNext hS hL hW (List.mem_range.1 hi)]
    simp (disch := omega) only [map_blk_upds_out, map_blk_upds_self]
    exact h v v' hv hv' hsucc i (List.mem_range.1 hi)

theorem eval_accRow (hS : Std D S) (hL : Large D (n := n)) (ρ : ℕ → Fin n) :
    Eval S D.accRow ρ ↔ AccRowS D S := by
  have hfr := fr_eq (D := D)
  have hk2 : 0 < D.k2 := by have := hL.k2_ge; omega
  unfold Data.accRow AccRowS
  simp only [Data.τ, Data.ι, Data.nb]
  rw [eval_alls_blk]
  apply forall_congr'; intro v; apply forall_congr'; intro hv
  rw [eval_imp, eval_tMax hS.lt (names_blk (by omega)), map_blk_upds_self _ _ _ hv, length_blk,
    Eval, eval_alls_blk]
  apply imp_congr_right; intro _
  apply and_congr (by rw [Eval, map_blk_upds_self _ _ _ hv])
  apply forall_congr'; intro w; apply forall_congr'; intro hw
  rw [eval_imp, eval_tZero hS.lt (names_blk (by omega)), eval_cellAt]
  simp (disch := omega) only [map_blk_upds_out, map_blk_upds_self]

/-! ### Reading the rows -/

theorem rows_sound (hL : Large D (n := n)) (hW : WF D) (hF : FunOK D S)
    (hstep : StepRowsS D S) (hacc : AccRowS D S) :
    (∀ t < n ^ D.k1 - 1, D.StepD (n ^ D.k2) (labF D S) (cellF D S) t) ∧
      labF D S (n ^ D.k1 - 1) = D.uAcc ∧ cellF D S (n ^ D.k1 - 1) D.sOut 0 = D.cAcc := by
  have hn : 0 < n := by have := hL.two_le; omega
  have hpos1 : 0 < n ^ D.k1 := pow_pos hn _
  have hpos2 : 0 < n ^ D.k2 := pow_pos hn _
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · intro i hi hla hwa
    have ht1 : t < n ^ D.k1 := by omega
    have ht2 : t + 1 < n ^ D.k1 := by omega
    have hhold : SitHoldsS D S (tup n D.k1 t) i := by
      refine ⟨?_, fun s hs r hr => ?_⟩
      · rw [hla]; exact (labF_spec hF ht1).2
      · have hr' : r < n ^ D.k2 :=
          lt_pow_of_lt hL (by have := hL.k2_ge; omega) (lt_trans hr hL.d_lt)
        rw [hwa s hs r hr]; exact (cellF_spec hF ht1 hs hr').2
    obtain ⟨hlab', hupd⟩ := hstep _ _ (length_tup ht1) (length_tup ht2)
      (by rw [tval_tup ht1, tval_tup ht2]) i hi hhold
    refine ⟨labF_eq hF ht2 (hW.na_lt i hi) hlab', fun s hs j hj => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hupd s hs _ (length_tup hj)
    rw [tval_tup hj] at h1 h2 h3
    have hmx := max_choice (D.pl i s) (D.cn i s)
    have hmx1 := le_max_left (D.pl i s) (D.cn i s)
    have hmx2 := le_max_right (D.pl i s) (D.cn i s)
    unfold Data.tabRowD
    split_ifs with hA hB
    · exact cellF_eq hF ht2 hs hj (hW.pu_lt i hi s hs j hA) (h1 j hA rfl)
    · have hm : j - D.pl i s < n ^ D.k2 := by omega
      have hm0 : j - D.pl i s + D.cn i s < n ^ D.k2 := by omega
      obtain ⟨hc, hcell⟩ := cellF_spec hF ht1 hs hm0
      exact cellF_eq hF ht2 hs hj hc (h2 _ _ (length_tup hm) (length_tup hm0)
        (by rw [tval_tup hm]; omega) (by rw [tval_tup hm0, tval_tup hm]) _ hc hcell)
    · have hm : j - D.pl i s < n ^ D.k2 := by omega
      refine cellF_eq hF ht2 hs hj hW.g_pos (h3 ⟨tup n D.k2 (j - D.pl i s), length_tup hm,
        by rw [tval_tup hm]; omega⟩ ?_)
      rintro ⟨m, m0, hm', hm0, hjm, hm0m⟩
      have := tval_lt hm0
      omega
  · have hT : n ^ D.k1 - 1 < n ^ D.k1 := by omega
    obtain ⟨h1, _⟩ := hacc _ (length_tup hT) (by rw [tval_tup hT]; omega)
    exact labF_eq hF hT hW.uAcc_lt h1
  · have hT : n ^ D.k1 - 1 < n ^ D.k1 := by omega
    obtain ⟨_, h2⟩ := hacc _ (length_tup hT) (by rw [tval_tup hT]; omega)
    exact cellF_eq hF hT hW.sOut_lt hpos2 hW.cAcc_lt (h2 _ (length_tup hpos2) (tval_tup hpos2))

theorem rows_complete (hL : Large D (n := n)) (hW : WF D) (lab : ℕ → ℕ)
    (cell : ℕ → ℕ → ℕ → ℕ)
    (hlabS : ∀ u < D.A0, ∀ v : List (Fin n), v.length = D.k1 → (S (labS u) v ↔ lab (tval n v) = u))
    (hcellS : ∀ s < D.KK, ∀ c < D.g, ∀ v w : List (Fin n), v.length = D.k1 → w.length = D.k2 →
      (S (D.cellS s c) (v ++ w) ↔ cell (tval n v) s (tval n w) = c))
    (hlab_lt : ∀ t < n ^ D.k1, lab t < D.A0)
    (hcell_lt : ∀ t < n ^ D.k1, ∀ s < D.KK, ∀ j < n ^ D.k2, cell t s j < D.g)
    (hstepD : ∀ t < n ^ D.k1 - 1, D.StepD (n ^ D.k2) lab cell t)
    (hacc1 : lab (n ^ D.k1 - 1) = D.uAcc) (hacc2 : cell (n ^ D.k1 - 1) D.sOut 0 = D.cAcc) :
    FunOK D S ∧ StepRowsS D S ∧ AccRowS D S := by
  refine ⟨⟨fun v hv => ⟨⟨lab (tval n v), hlab_lt _ (tval_lt hv),
      (hlabS _ (hlab_lt _ (tval_lt hv)) v hv).2 rfl⟩, fun u hu u' hu' huu' ⟨h1, h2⟩ => ?_⟩,
    fun v w hv hw s hs => ⟨⟨cell (tval n v) s (tval n w),
      hcell_lt _ (tval_lt hv) s hs _ (tval_lt hw),
      (hcellS s hs _ (hcell_lt _ (tval_lt hv) s hs _ (tval_lt hw)) v w hv hw).2 rfl⟩,
      fun c hc c' hc' hcc' ⟨h1, h2⟩ => ?_⟩⟩, ?_, ?_⟩
  · rw [hlabS u hu v hv] at h1; rw [hlabS u' hu' v hv] at h2; omega
  · rw [hcellS s hs c hc v w hv hw] at h1; rw [hcellS s hs c' hc' v w hv hw] at h2; omega
  · intro v v' hv hv' hsucc i hi ⟨hl, hc⟩
    have hv'lt := tval_lt hv'
    have ht : tval n v < n ^ D.k1 - 1 := by omega
    have hla : lab (tval n v) = D.la i := (hlabS _ (hW.la_lt i hi) v hv).1 hl
    have hwa : ∀ s < D.KK, ∀ r < D.d, D.wa i s r = cell (tval n v) s r := by
      intro s hs r hr
      have hr' : r < n ^ D.k2 :=
        lt_pow_of_lt hL (by have := hL.k2_ge; omega) (lt_trans hr hL.d_lt)
      have := (hcellS s hs _ (hW.wa_lt i hi s hs r hr) v _ hv (length_tup hr')).1 (hc s hs r hr)
      rw [tval_tup hr'] at this
      exact this.symm
    obtain ⟨hlab1, hcell1⟩ := hstepD _ ht i hi hla.symm hwa
    refine ⟨(hlabS _ (hW.na_lt i hi) v' hv').2 (by rw [hsucc]; exact hlab1),
      fun s hs w hw => ⟨?_, ?_, ?_⟩⟩
    · intro r hr hwr
      rw [hcellS s hs _ (hW.pu_lt i hi s hs r hr) v' w hv' hw, hsucc,
        hcell1 s hs _ (tval_lt hw), hwr]
      unfold Data.tabRowD
      simp only [hr, ↓reduceIte]
    · intro m m0 hm hm0 hwm hm0m c hc hcell
      rw [hcellS s hs c hc v m0 hv hm0] at hcell
      rw [hcellS s hs c hc v' w hv' hw, hsucc, hcell1 s hs _ (tval_lt hw)]
      have hlt0 := tval_lt hm0
      have hwlt := tval_lt hw
      have hmx := max_choice (D.pl i s) (D.cn i s)
      have hmx1 := le_max_left (D.pl i s) (D.cn i s)
      have hmx2 := le_max_right (D.pl i s) (D.cn i s)
      have hnot : ¬ tval n w < D.pl i s := by omega
      have hcond : tval n w < n ^ D.k2 - max (D.pl i s) (D.cn i s) + D.pl i s := by
        rcases max_choice (D.pl i s) (D.cn i s) with h | h <;> rw [h] <;>
          generalize n ^ D.k2 = H at hlt0 hwlt ⊢ <;> omega
      unfold Data.tabRowD
      simp only [hnot, hcond, ↓reduceIte]
      rw [show tval n w - D.pl i s + D.cn i s = tval n m0 by omega]
      exact hcell
    · rintro ⟨m, hm, hwm⟩ hne
      rw [hcellS s hs 0 hW.g_pos v' w hv' hw, hsucc, hcell1 s hs _ (tval_lt hw)]
      have hmx := max_choice (D.pl i s) (D.cn i s)
      have hmx1 := le_max_left (D.pl i s) (D.cn i s)
      have hmx2 := le_max_right (D.pl i s) (D.cn i s)
      have hwlt := tval_lt hw
      have hnot : ¬ tval n w < D.pl i s := by omega
      unfold Data.tabRowD
      simp only [hnot, ↓reduceIte]
      split_ifs with hB
      swap
      · rfl
      exfalso
      have hm0 : tval n w - D.pl i s + D.cn i s < n ^ D.k2 := by
        rcases max_choice (D.pl i s) (D.cn i s) with h | h <;> rw [h] at hB <;>
          generalize n ^ D.k2 = H at hB hwlt ⊢ <;> omega
      exact hne ⟨m, tup n D.k2 (tval n w - D.pl i s + D.cn i s), hm, length_tup hm0, hwm,
        by rw [tval_tup hm0]; omega⟩
  · intro v hv hT
    have hv' : tval n v = n ^ D.k1 - 1 := by omega
    refine ⟨(hlabS _ hW.uAcc_lt v hv).2 (by rw [hv']; exact hacc1), fun w hw hw0 => ?_⟩
    exact (hcellS _ hW.sOut_lt _ hW.cAcc_lt v w hv hw).2 (by rw [hv', hw0]; exact hacc2)

/-- **The tableau sentence under the standard interpretation.** Under the standard interpretation,
the size assumptions and well-formed data, the tableau sentence holds under an assignment if and
only if the tableau relations are functional, every row follows from the previous one, the last row
accepts, and the first row with its constants holds under that assignment. -/
theorem eval_tableau (hS : Std D S) (hL : Large D (n := n)) (hW : WF D) (ρ : ℕ → Fin n) :
    Eval S D.tableau ρ ↔
      FunOK D S ∧ StepRowsS D S ∧ AccRowS D S ∧ Eval S D.constPart ρ := by
  have hord : Eval S (orderAx ltS) ρ := by
    rw [eval_orderAx]
    simp only [hS.lt]
    exact ⟨fun a => lt_irrefl a, fun a b c => lt_trans, fun a b h => lt_or_gt_of_ne h⟩
  have hadd : Eval S (addAx ltS addS D.k2) ρ := (eval_addAx hS.lt addS D.k2 ρ).2 hS.add
  have hmul : Eval S (mulAx ltS addS mulS D.k2) ρ :=
    (eval_mulAx hS.lt addS mulS D.k2 hS.add ρ).2 hS.mul
  have hcnt : Eval S (cntAx ltS cntS) ρ := (eval_cntAx hS.lt cntS ρ).2 hS.cnt
  simp only [Data.tableau, eval_conj, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, eval_functional, eval_stepRows hS hL hW, eval_accRow hS hL]
  tauto

end Sentence

end MetaMathlibExt.Complexity.KeyTheorems.Fagin
