/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.CountingCookLevin.Gen

/-!
# Counting Cook–Levin: the emission phase of the generator

From the counters left by the precomputation, the generator runs the certificate loop, the chain
of situation units of row `0` and the row loop (with the cell loop inside each row), and leaves
the dense encoding of the uniqueness clauses `extra` on its output stack (`main_run`).
-/

@[expose] public section

namespace Cslib.Complexity.CountingCookLevin.Gen

open MetaMathlibExt MetaMathlibExt.TM2Program Cslib.Complexity.DenseSAT Turing Function
open Cslib.Complexity.CookLevin
open Cslib.Complexity.CookLevin.Family (Layout)
open Cslib.Complexity.CookLevin.CounterView (SK SΓ st st_c st_out emitS incS drainS copyS
  mulS_run bud_st stLoop)

-- Counters at the start of the emission phase. Let $P$ be parameters whose layout has label/state
-- block size $A$, $K$ stacks and $g$ symbol codes, and let $T, H, n_x, p_n \in \mathbb{N}$; write
-- $W = A + K H g$. Counter values $f$ satisfy the condition when the counters $Q$, $AD$, $TMP$,
-- $c_1$, $c_2$, $P$, $RB$, $T_d$, $CB$, $BD$, $ZR$, $CU$ and $PD$ are $0$, $P_n = p_n$, $T_c = T +
-- 1$, $G_c = g$, $W_c = W$, $KH = K H$, $V_c = (T + 1) W$ and $ZB = A + (k_0 H + n_x) g$; the other
-- counters are arbitrary.
structure MainOK (P : Par) (T H nx pn : ℕ) (f : CK → ℕ) : Prop where
  rest : Rest f
  RB : f .RB = 0
  Td : f .Td = 0
  CB : f .CB = 0
  BD : f .BD = 0
  ZR : f .ZR = 0
  CU : f .CU = 0
  PD : f .PD = 0
  Pn : f .Pn = pn
  Tc : f .Tc = T + 1
  Gc : f .Gc = P.L.g
  Wc : f .Wc = P.L.rowW H
  KH : f .KH = P.L.KK * H
  Vc : f .Vc = P.L.numVars T H
  ZB : f .ZB = P.L.A + (P.k0 * H + nx) * P.L.g

-- Layout conditions of the emission phase. For parameters $P$ whose layout has label/state block
-- size $A$, $K$ stacks and $g$ symbol codes, and $H, n_x, p_n \in \mathbb{N}$: $A_0 \le A$, $k_0 <
-- K$, $g > 0$ and $n_x + p_n \le H$.
structure LayOK (P : Par) (H nx pn : ℕ) : Prop where
  A0 : P.A0 ≤ P.L.A
  k0 : P.k0 < P.L.KK
  g : 0 < P.L.g
  cert : nx + pn ≤ H

theorem row_add_le {L : Layout} {T H t : ℕ} (ht : t ≤ T) :
    t * L.rowW H + L.rowW H ≤ L.numVars T H := by
  have := Nat.mul_le_mul_right (L.rowW H) (show t + 1 ≤ T + 1 by omega)
  rw [Nat.add_one_mul] at this
  exact this

theorem cert_pos {L : Layout} {H k0 nx i : ℕ} :
    i * L.g + (L.A + (k0 * H + nx) * L.g) = L.cIdx H 0 k0 (nx + i) 0 := by
  unfold Layout.cIdx; ring

theorem cert_lt {L : Layout} {T H k0 j : ℕ} (hk : k0 < L.KK) (hj : j < H) (hg : 0 < L.g) :
    L.cIdx H 0 k0 j 0 < L.numVars T H := by
  have h1 := Family.cIdx_lt_next_row (L := L) (H := H) (t := 0) hk hj hg
  have h2 := row_add_le (L := L) (T := T) (H := H) (Nat.zero_le T)
  simp only [Nat.zero_add, Nat.one_mul, Nat.zero_mul] at h1 h2
  omega

theorem encodeCNF_append (φ ψ : CNF) : encodeCNF (φ ++ ψ) = encodeCNF φ ++ encodeCNF ψ :=
  List.flatMap_append

-- Step budget of one round of the certificate loop. For $V, p_n, g \in \mathbb{N}$, $2 V + 2 + (p_n
-- (2 g + 3) + p_n + 2) + \mathrm{clB}(V) + (V + 1)$.
def certB (V pn g : ℕ) : ℕ := 2 * V + 2 + (pn * (2 * g + 3) + pn + 2) + clB V + (V + 1)

-- Step budget of one round of the cell loop. For $V, KH, g \in \mathbb{N}$, $2 V + 3 + (KH (2 g +
-- 3) + KH + 2) + g^2 \, \mathrm{clB}(V) + (V + 1)$.
def cellB (V KH g : ℕ) : ℕ :=
  2 * V + 2 + 1 + (KH * (2 * g + 3) + KH + 2) + g * g * clB V + (V + 1)

-- Step budget of one round of the row loop. For $V, T, W, KH, g, N, A_0 \in \mathbb{N}$, $(T + 1)(2
-- W + 3) + T + 3 + (KH (\mathrm{cellB}(V, KH, g) + 1) + KH + 2) + (N^2 + A_0^2) \, \mathrm{clB}(V)
-- + (V + 1)$.
def rowB (V T W KH g N A0 : ℕ) : ℕ :=
  (T + 1) * (2 * W + 3) + (T + 1) + 2 + (KH * (cellB V KH g + 1) + KH + 2) +
    N * N * clB V + A0 * A0 * clB V + (V + 1)

section Main

variable {P : Par}

theorem cert_loop {T H nx pn : ℕ} {f : CK → ℕ} (hm : MainOK P T H nx pn f)
    (hl : LayOK P H nx pn) (o : List Bool) (v : Bool) :
    RunLe (prog P) (pn * (certB (P.L.numVars T H) pn P.L.g + 1) + pn + 2)
      ⟨some .chd, v, st f o⟩
      ⟨some GL.suStart, false, st f (encodeCNF (certUnits P.L P.k0 T H nx pn) ++ o)⟩ := by
  set V := P.L.numVars T H with hV
  rw [certUnits, encodeCNF_map]
  refine stLoop (M := prog P) (c := .Pn) (cd := .PD) (head := .chd) (body := .cb1)
    (rest := .crest) (next := GL.suStart) rfl rfl (by decide) pn _
    (fun i => encodeClause (negUnit V (P.L.cIdx H 0 P.k0 (nx + i) 0))) f hm.Pn hm.PD ?_ v o
  intro t ht o
  refine ⟨false, ?_⟩
  set zb := P.L.A + (P.k0 * H + nx) * P.L.g with hzb
  set G := update (update f .Pn t) .PD (pn - t) with hG
  have gv : ∀ x, x ≠ .Pn → x ≠ .PD → G x = f x := fun x h1 h2 => by
    rw [hG, update_of_ne h2, update_of_ne h1]
  have gPn : G .Pn = t := by rw [hG, update_of_ne (by decide), update_self]
  have gZB : G .ZB = zb := (gv _ (by decide) (by decide)).trans hm.ZB
  have gCU : G .CU = 0 := (gv _ (by decide) (by decide)).trans hm.CU
  have gGc : G .Gc = P.L.g := (gv _ (by decide) (by decide)).trans hm.Gc
  have hpos : P.L.cIdx H 0 P.k0 (nx + t) 0 < V := cert_lt hl.k0 (by have := hl.cert; omega) hl.g
  have hpos' : t * P.L.g + zb < V := by rw [hzb, cert_pos]; exact hpos
  refine Bud.start ?_
  refine (copyS (M := prog P) (l₁ := .cb1) (l₂ := .cb2) (next := .mul .cm .head) (a := .ZB)
    (c := .CU) (t := .TMP) rfl rfl (by decide) (by decide) (by decide) G
    (by rw [gv _ (by decide) (by decide)]; exact hm.rest.tmp) true o).bud ?_
  rw [gZB, gCU, Nat.add_zero]
  refine (mulS_run (M := prog P) (mk := GL.mul .cm) (next := .e00 .cu) (a := .Pn) (ad := .AD)
    (b := .Gc) (c := .CU) (t := .TMP) (fun _ => rfl) (by decide) (update G .CU zb)
    (by simp [gv, hm.rest.AD]) (by simp [gv, hm.rest.tmp]) false o).bud ?_
  have e1 : (update G .CU zb) .Pn = t := by simp [gPn]
  have e2 : (update G .CU zb) .Gc = P.L.g := by simp [gGc]
  rw [e1, e2, update_idem, update_self]
  have r := unit_run (P := P) (V := V) (CL.cu) rfl (update G .CU (t * P.L.g + zb))
    ⟨by simp [gv, hm.rest.Q], by simp [gv, hm.rest.AD], by simp [gv, hm.rest.tmp],
      by simp [gv, hm.rest.c1], by simp [gv, hm.rest.c2], by simp [gv, hm.rest.P]⟩
    (by simp [gv, hm.Vc, hV]) (by simpa [CL.bc, CL.hi] using hpos') o false
  rw [show (update G .CU (t * P.L.g + zb)) (CL.cu : Cls P).bc + (CL.cu : Cls P).hi =
      P.L.cIdx H 0 P.k0 (nx + t) 0 by
    simp only [CL.bc, CL.hi, update_self, Nat.add_zero]; rw [hzb]; exact cert_pos] at r
  refine r.bud ?_
  refine (drainS (M := prog P) (self := .cdr) (next := .chd) (x := .CU) rfl _ false _).bud ?_
  refine Bud.fin ?_ ?_
  · simp only [update_self]
    have h1 : t * (2 * P.L.g + 3) ≤ pn * (2 * P.L.g + 3) := Nat.mul_le_mul_right _ ht.le
    unfold certB; omega
  · rw [update_idem, update_eq_self_iff.mpr gCU.symm]

theorem cell_body {T H nx pn t : ℕ} {f : CK → ℕ} (hm : MainOK P T H nx pn f)
    (ht : t ≤ T) (b : ℕ) (hb : b < P.L.KK * H) (o : List Bool) :
    let F1 := update (update (update (update f .Tc t) .Td (T + 1 - t)) .RB
      (t * P.L.rowW H)) .KH b
    let G := update F1 .BD (P.L.KK * H - b)
    RunLe (prog P) (cellB (P.L.numVars T H) (P.L.KK * H) P.L.g)
      ⟨some .bc1, true, st G o⟩
      ⟨some .bhd, false, st G (encodeCNF (blockPairs (P.L.numVars T H)
        (P.L.xIdx H t (P.L.A + b * P.L.g)) P.L.g) ++ o)⟩ := by
  intro F1 G
  set V := P.L.numVars T H with hV
  set W := P.L.rowW H with hW
  have gv : ∀ x, x ≠ .Tc → x ≠ .Td → x ≠ .RB → x ≠ .KH → x ≠ .BD → G x = f x :=
    fun x h1 h2 h3 h4 h5 => by
      simp only [G, F1, update_of_ne h1, update_of_ne h2, update_of_ne h3, update_of_ne h4,
        update_of_ne h5]
  have gRB : G .RB = t * W := by simp [G, F1, hW]
  have gKH : G .KH = b := by simp [G, F1]
  have gCB : G .CB = 0 := (gv _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    hm.CB
  have gGc : G .Gc = P.L.g :=
    (gv _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hm.Gc
  have gTMP : G .TMP = 0 :=
    (gv _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hm.rest.tmp
  have gAD : G .AD = 0 :=
    (gv _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hm.rest.AD
  have hrow : t * W + W ≤ V := row_add_le (L := P.L) (H := H) ht
  have hWd : W = P.L.A + P.L.KK * (H * P.L.g) := rfl
  have hb1 : (b + 1) * P.L.g ≤ P.L.KK * H * P.L.g := Nat.mul_le_mul_right _ hb
  have hassoc : P.L.KK * H * P.L.g = P.L.KK * (H * P.L.g) := Nat.mul_assoc _ _ _
  have hb2 : (b + 1) * P.L.g = b * P.L.g + P.L.g := Nat.add_one_mul _ _
  have hlt : b * P.L.g + (P.L.A + t * W) + P.L.g ≤ V := by omega
  refine Bud.start ?_
  refine (copyS (M := prog P) (l₁ := .bc1) (l₂ := .bc2) (next := .bA) (a := .RB)
    (c := .CB) (t := .TMP) rfl rfl (by decide) (by decide) (by decide) G gTMP true o).bud ?_
  rw [gRB, gCB, Nat.add_zero]
  refine (emitS (M := prog P) (self := .bA) (next := .mul .bm .head) (x := .CB) rfl _ false
    o).bud ?_
  rw [update_idem, update_self]
  refine (mulS_run (M := prog P) (mk := GL.mul .bm) (next := GL.celStart) (a := .KH) (ad := .AD)
    (b := .Gc) (c := .CB) (t := .TMP) (fun _ => rfl) (by decide)
    (update G .CB (P.L.A + t * W)) (by simp [gAD]) (by simp [gTMP]) false o).bud ?_
  have e1 : (update G .CB (P.L.A + t * W)) .KH = b := by simp [gKH]
  have e2 : (update G .CB (P.L.A + t * W)) .Gc = P.L.g := by simp [gGc]
  rw [e1, e2, update_idem, update_self]
  have r := cel_chain (P := P) (V := V) (update G .CB (b * P.L.g + (P.L.A + t * W)))
    ⟨by simp [gv, hm.rest.Q], by simp [gAD], by simp [gTMP],
      by simp [gv, hm.rest.c1], by simp [gv, hm.rest.c2], by simp [gv, hm.rest.P]⟩
    (by simp [gv, hm.Vc, hV]) (by simp only [update_self]; omega) o
  rw [update_self] at r
  rw [show P.L.xIdx H t (P.L.A + b * P.L.g) = b * P.L.g + (P.L.A + t * W) by
    change t * W + (P.L.A + b * P.L.g) = b * P.L.g + (P.L.A + t * W); omega]
  refine r.bud ?_
  refine (drainS (M := prog P) (self := .bdr) (next := .bhd) (x := .CB) rfl _ false _).bud ?_
  refine Bud.fin ?_ ?_
  · simp only [update_self]
    have h1 : b * (2 * P.L.g + 3) ≤ P.L.KK * H * (2 * P.L.g + 3) := Nat.mul_le_mul_right _ hb.le
    unfold cellB; omega
  · rw [update_idem, update_eq_self_iff.mpr gCB.symm]

theorem row_body {T H nx pn t : ℕ} {f : CK → ℕ} (hm : MainOK P T H nx pn f)
    (hl : LayOK P H nx pn) (ht : t ≤ T) (o : List Bool) :
    let G := update (update f .Tc t) .Td (T + 1 - t)
    RunLe (prog P) (rowB (P.L.numVars T H) T (P.L.rowW H) (P.L.KK * H) P.L.g P.N P.A0)
      ⟨some (.mul .rm .head), true, st G o⟩
      ⟨some .rhd, false, st G (encodeCNF (rowPairs P.L P.A0 T H t) ++ o)⟩ := by
  intro G
  set V := P.L.numVars T H with hV
  set W := P.L.rowW H with hW
  have gv : ∀ x, x ≠ .Tc → x ≠ .Td → G x = f x := fun x h1 h2 => by
    simp only [G, update_of_ne h1, update_of_ne h2]
  have gTc : G .Tc = t := by simp [G]
  have gWc : G .Wc = W := (gv _ (by decide) (by decide)).trans hm.Wc
  have gRB : G .RB = 0 := (gv _ (by decide) (by decide)).trans hm.RB
  have gKH : G .KH = P.L.KK * H := (gv _ (by decide) (by decide)).trans hm.KH
  have gBD : G .BD = 0 := (gv _ (by decide) (by decide)).trans hm.BD
  have gAD : G .AD = 0 := (gv _ (by decide) (by decide)).trans hm.rest.AD
  have gTMP : G .TMP = 0 := (gv _ (by decide) (by decide)).trans hm.rest.tmp
  have hrow : t * W + W ≤ V := row_add_le (L := P.L) (H := H) ht
  have hAW : P.L.A ≤ W := Nat.le_add_right _ _
  have hA := hl.A0
  have hN : P.N = P.L.A - P.A0 := rfl
  have hR : Rest (update G .RB (t * W)) :=
    ⟨by simp [gv, hm.rest.Q], by simp [gAD], by simp [gTMP], by simp [gv, hm.rest.c1],
      by simp [gv, hm.rest.c2], by simp [gv, hm.rest.P]⟩
  have hVc : (update G .RB (t * W)) .Vc = V := by simp [gv, hm.Vc, hV]
  refine Bud.start ?_
  refine (mulS_run (M := prog P) (mk := GL.mul .rm) (next := .bhd) (a := .Tc) (ad := .AD)
    (b := .Wc) (c := .RB) (t := .TMP) (fun _ => rfl) (by decide) G gAD gTMP true o).bud ?_
  rw [gTc, gWc, gRB, Nat.add_zero]
  have hcl := stLoop (M := prog P) (c := .KH) (cd := .BD) (head := .bhd) (body := .bc1)
    (rest := .brest) (next := GL.sitStart) rfl rfl (by decide) (P.L.KK * H)
    (cellB V (P.L.KK * H) P.L.g)
    (fun b => encodeCNF (blockPairs V (P.L.xIdx H t (P.L.A + b * P.L.g)) P.L.g))
    (update G .RB (t * W)) (by simp [gKH]) (by simp [gBD])
    (fun b hb o => ⟨false, cell_body hm ht b hb o⟩) false o
  refine hcl.bud ?_
  refine (sit_chain (P := P) (V := V) (update G .RB (t * W)) hR hVc
    (by simp only [update_self]; omega) _).bud ?_
  refine (lab_chain (P := P) (V := V) (update G .RB (t * W)) hR hVc
    (by simp only [update_self]; omega) _).bud ?_
  refine (drainS (M := prog P) (self := .rdr) (next := .rhd) (x := .RB) rfl _ false _).bud ?_
  refine Bud.fin ?_ ?_
  · simp only [update_self]
    have h1 : t * (2 * W + 3) ≤ (T + 1) * (2 * W + 3) := Nat.mul_le_mul_right _ (by omega)
    unfold rowB; omega
  · have hrp : encodeCNF (rowPairs P.L P.A0 T H t) =
        encodeCNF (blockPairs V (t * W) P.A0) ++ (encodeCNF (blockPairs V (t * W + P.A0) P.N) ++
          (List.range (P.L.KK * H)).flatMap fun b =>
            encodeCNF (blockPairs V (P.L.xIdx H t (P.L.A + b * P.L.g)) P.L.g)) := by
      rw [rowPairs, encodeCNF_append, encodeCNF_append, encodeCNF_flatMap]; rfl
    simp only [update_self]
    rw [update_idem, update_eq_self_iff.mpr gRB.symm, hrp, List.append_assoc, List.append_assoc]

theorem row_loop {T H nx pn : ℕ} {f : CK → ℕ} (hm : MainOK P T H nx pn f)
    (hl : LayOK P H nx pn) (o : List Bool) (v : Bool) :
    RunLe (prog P) ((T + 1) * (rowB (P.L.numVars T H) T (P.L.rowW H) (P.L.KK * H) P.L.g P.N
        P.A0 + 1) + (T + 1) + 2) ⟨some .rhd, v, st f o⟩
      ⟨some .done, false, st f
        (encodeCNF ((List.range (T + 1)).flatMap (rowPairs P.L P.A0 T H)) ++ o)⟩ := by
  rw [encodeCNF_flatMap]
  exact stLoop (M := prog P) (c := .Tc) (cd := .Td) (head := .rhd) (body := .mul .rm .head)
    (rest := .rrest) (next := .done) rfl rfl (by decide) (T + 1) _ _ f hm.Tc hm.Td
    (fun t ht o => ⟨false, row_body hm hl (by omega) o⟩) v o

-- Step budget of the emission phase. For $V, T, W, KH, g, N, A_0, p_n \in \mathbb{N}$, $p_n
-- (\mathrm{certB}(V, p_n, g) + 1) + p_n + 2 + N \, \mathrm{clB}(V) + (T + 1)(\mathrm{rowB}(V, T, W,
-- KH, g, N, A_0) + 1) + T + 3$.
def mainB (V T W KH g N A0 pn : ℕ) : ℕ :=
  pn * (certB V pn g + 1) + pn + 2 + N * clB V + ((T + 1) * (rowB V T W KH g N A0 + 1) +
    (T + 1) + 2)

-- Run of the emission phase. Let $P$ be parameters whose layout has label/state block size $A$, $K$
-- stacks and $g$ symbol codes, let $T, H, n_x, p_n \in \mathbb{N}$ satisfy `LayOK`, and let counter
-- values $f$ satisfy `MainOK` for $T$, $H$, $n_x$, $p_n$; write $W = A + K H g$ and $V = (T + 1)
-- W$. Then for every output list $o$ and flag $v$, the generator `prog P` runs within
-- $\mathrm{mainB}(V, T, W, K H, g, A - A_0, A_0, p_n)$ steps from label `chd` with flag $v$,
-- counters $f$ and output $o$ to label `done` with flag `false`, counters $f$ and output the dense
-- encoding of the uniqueness clauses `extra` of the layout for $A_0$, $k_0$, $T$, $H$, $n_x$, $p_n$
-- followed by $o$.
theorem main_run {T H nx pn : ℕ} {f : CK → ℕ} (hm : MainOK P T H nx pn f)
    (hl : LayOK P H nx pn) (o : List Bool) (v : Bool) :
    RunLe (prog P) (mainB (P.L.numVars T H) T (P.L.rowW H) (P.L.KK * H) P.L.g P.N P.A0 pn)
      ⟨some .chd, v, st f o⟩
      ⟨some .done, false, st f (encodeCNF (extra P.L P.A0 P.k0 T H nx pn) ++ o)⟩ := by
  have h0 := row_add_le (L := P.L) (T := T) (H := H) (Nat.zero_le T)
  have hAW : P.L.A ≤ P.L.rowW H := Nat.le_add_right _ _
  have hA := hl.A0
  have hN : P.N = P.L.A - P.A0 := rfl
  have r1 := cert_loop hm hl o v
  have r2 := su_chain (P := P) (V := P.L.numVars T H) f hm.rest hm.Vc (by rw [hm.ZR]; omega)
    (encodeCNF (certUnits P.L P.k0 T H nx pn) ++ o)
  have hsu : (List.range P.N).flatMap
      (fun i => encodeClause (negUnit (P.L.numVars T H) (f .ZR + (P.A0 + i)))) =
      encodeCNF (sitUnits P.L P.A0 T H) := by
    rw [sitUnits, encodeCNF_map, hm.ZR]
    congr 1
    funext i
    simp [Layout.xIdx]
  rw [hsu] at r2
  have r3 := row_loop hm hl (encodeCNF (sitUnits P.L P.A0 T H) ++
    (encodeCNF (certUnits P.L P.k0 T H nx pn) ++ o)) false
  have e : encodeCNF (extra P.L P.A0 P.k0 T H nx pn) ++ o =
      encodeCNF ((List.range (T + 1)).flatMap (rowPairs P.L P.A0 T H)) ++
        (encodeCNF (sitUnits P.L P.A0 T H) ++ (encodeCNF (certUnits P.L P.k0 T H nx pn) ++ o)) := by
    simp only [extra, encodeCNF_append, List.append_assoc]
  rw [e]
  exact (r1.trans (r2.trans r3)).mono (by unfold mainB; omega)

end Main

end Cslib.Complexity.CountingCookLevin.Gen
