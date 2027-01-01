/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Immerman.Setup
public import CSLibExt.Computability.Complexity.ConfigGraph.Routines
public import CSLibExt.Computability.Complexity.RegProgNL.MemNL

/-!
# Nondeterministic logarithmic space is closed under complement

For a language $L$ decided by a nondeterministic multi-tape machine $M$ in logarithmic space, the
inductive-counting program (`Cslib.Complexity.Immerman.PresentedGraph.prog`) runs on the graph of
window configurations of $M$ on the input $x$ (`Cslib.Complexity.ConfigGraph`), coded as bitstrings
of a width $w = O(\log |x|)$ and queried through register-program routines that read the input
through the oracle of `Cslib.Complexity.RegProgNL`. It accepts exactly when no accepting window
configuration is reachable, that is, when $x \notin L$; by
`Cslib.Complexity.RegProgNL.mem_NL_of_exec` the complement of $L$ is in NL.

The method is that of N. Immerman, "Nondeterministic space is closed under complementation",
SIAM Journal on Computing 17 (1988), 935-938, and R. Szelepcsényi, "The method of forced
enumeration for nondeterministic automata", Acta Informatica 26 (1988), 279-284.

## Main results

- `Cslib.Complexity.Immerman.compl_mem_NL`: if $L \in \mathrm{NL}$, then $L^c \in \mathrm{NL}$.
-/

@[expose] public section

namespace Cslib.Complexity.Immerman

open Function _root_.Turing Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE
open Cslib.Complexity.RegProgNL (NLOracle nlRet addrVal symBits mem_NL_of_exec)
open Cslib.Complexity.FOTC.Internal (WinCfg winInit winAccepts inputTapeAt)
open Cslib.Complexity.ConfigGraph (WStep decode decode_of_valid decode_code Valid
  PosFits width rowW code length_code ruler optBits Scr initCode validTest accTest stepTest
  rB rK exec_initCode exec_validTest exec_accTest exec_stepTest stepTest_inv mem_iff_reach
  noCall_initCode noCall_validTest noCall_accTest)

/-! ### Values of codes -/

/-- **The value of a bitstring.** `codeValue l` is a number $v < 2^{|l|}$ with `bin |l| v = l`. -/
noncomputable def codeValue (l : List Bool) : ℕ := Classical.choose (exists_bin l)

-- **Specification of `codeValue`.**
theorem codeValue_spec (l : List Bool) : codeValue l < 2 ^ l.length ∧ bin l.length
    (codeValue l) = l :=
  Classical.choose_spec (exists_bin l)

-- **The value of a numeral.** If $v < 2^w$, then `codeValue (bin w v) = v`.
theorem codeValue_bin {w v : ℕ} (hv : v < 2 ^ w) : codeValue (bin w v) = v := by
  have h := codeValue_spec (bin w v)
  rw [length_bin] at h
  exact (bin_inj w _ _ h.1 hv).1 h.2

/-! ### The graph of window configurations on codes -/

section graph

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]

omit [DecidableEq State] in
-- **Decoding to a configuration gives its code.**
private theorem code_of_decode {n S : ℕ} {l : List Bool} {c : WinCfg k State n S}
    (h : decode l = some c) : code c = l := by
  unfold decode at h
  split at h
  · rename_i hv
    obtain rfl := Option.some.inj h
    exact hv.choose_spec
  · exact absurd h (by simp)

omit [DecidableEq State] in
-- **Invalid codes do not decode.**
private theorem decode_of_not_valid {n S : ℕ} {l : List Bool} (h : ¬ Valid k State n S l) :
    (decode l : Option (WinCfg k State n S)) = none := by
  unfold decode
  simp [h]

/-- **Edges between codes.** If `PosFits |x| S`, then `codeEdge M x S w a b` is `true` exactly when
`bin w a` and `bin w b` are the codes of window configurations $c$, $c'$ of radius $S$ on the input
$x$ with `WStep M x c c'`. Without this condition two configurations that differ in the input head
position can have the same code (for $S = 0$ and $|x| = 1$ the positions $0$ and $2$ do), and the
value is that for the configurations which `decode` picks. -/
noncomputable def codeEdge (M : MultiTapeNTM k Bool State) (x : List Bool) (S w a b : ℕ) : Bool :=
  match (decode (bin w a) : Option (WinCfg k State x.length S)),
    (decode (bin w b) : Option (WinCfg k State x.length S)) with
  | some c, some c' => decide (WStep M x c c')
  | _, _ => false

/-- **Accepting codes.** `codeAccepts k State n S w a` is `true` exactly when `bin w a` is the code
of an accepting window configuration of radius $S$ for inputs of length $n$. -/
noncomputable def codeAccepts (k : ℕ) (State : Type) [Fintype State] [DecidableEq State]
    (n S w a : ℕ) :
    Bool :=
  match (decode (bin w a) : Option (WinCfg k State n S)) with
  | some c => decide (winAccepts c)
  | none => false

/-- **Reachability on codes is reachability of window configurations.** If `PosFits |x| S` and
$w$ = `width k State S`, an accepting code is reachable from the value of the code of the
initial window configuration, by edges `codeEdge` into codes below $2^w$, exactly when an accepting
window configuration is reachable from the initial one by `WStep`. -/
theorem reach_codes_iff {M : MultiTapeNTM k Bool State} {x : List Bool} {S : ℕ}
    (hP : PosFits x.length S) :
    (∃ u, Relation.ReflTransGen
        (fun a b => b < 2 ^ width k State S ∧ codeEdge M x S (width k State S) a b = true)
        (codeValue (code (winInit M x.length S))) u ∧ codeAccepts k State x.length S
            (width k State S) u = true) ↔
      ∃ v, Relation.ReflTransGen (WStep M x) (winInit M x.length S) v ∧ winAccepts v := by
  set w := width k State S with hw
  have hlt : ∀ c : WinCfg k State x.length S, codeValue (code c) < 2 ^ w := fun c => by
    simpa [hw] using (codeValue_spec (code c)).1
  have hbin : ∀ c : WinCfg k State x.length S, bin w (codeValue (code c)) = code c := fun c => by
    simpa [hw] using (codeValue_spec (code c)).2
  have hdec : ∀ c : WinCfg k State x.length S,
      (decode (bin w (codeValue (code c))) : Option
          (WinCfg k State x.length S)) = some c := fun c => by
    rw [hbin]; exact decode_code hP c
  have hE : ∀ c c' : WinCfg k State x.length S,
      codeEdge M x S w (codeValue (code c)) (codeValue (code c')) = decide
          (WStep M x c c') := fun c c' => by
    simp only [codeEdge, hdec]
  have hA : ∀ c : WinCfg k State x.length S,
      codeAccepts k State x.length S w (codeValue (code c)) = decide (winAccepts c) := fun c => by
    simp only [codeAccepts, hdec]
  constructor
  · rintro ⟨u, hu, hacc⟩
    have key : ∀ u, Relation.ReflTransGen (fun a b => b < 2 ^ w ∧ codeEdge M x S w a b = true)
        (codeValue (code (winInit M x.length S))) u →
        ∃ v, Relation.ReflTransGen (WStep M x) (winInit M x.length S) v ∧
          u = codeValue (code v) := by
      intro u hu
      induction hu with
      | refl => exact ⟨_, .refl, rfl⟩
      | @tail _ b _ hab ih =>
        obtain ⟨v, hv, rfl⟩ := ih
        obtain ⟨hb, he⟩ := hab
        cases hd : (decode (bin w b) : Option (WinCfg k State x.length S)) with
        | none => simp only [codeEdge, hdec, hd] at he; exact absurd he (by decide)
        | some c' =>
          simp only [codeEdge, hdec, hd, decide_eq_true_eq] at he
          refine ⟨c', hv.tail he, ?_⟩
          rw [code_of_decode hd, codeValue_bin hb]
    obtain ⟨v, hv, rfl⟩ := key u hu
    refine ⟨v, hv, ?_⟩
    rw [hA] at hacc
    exact of_decide_eq_true hacc
  · rintro ⟨v, hv, hacc⟩
    refine ⟨codeValue (code v), ?_, by rw [hA]; exact decide_eq_true hacc⟩
    clear hacc
    induction hv with
    | refl => exact .refl
    | tail _ hab ih =>
      exact ih.tail ⟨hlt _, by rw [hE]; exact decide_eq_true hab⟩

end graph

/-! ### The routines on codes -/

section routines

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]

/-- **Scratch registers of the configuration routines.** -/
def instScratch : Scr (CountReg ⊕ InstReg) :=
    ⟨.inr .st, .inr .tA, .inr .tB, .inr .tC, .inr .out, .inr .d1, .inr .d2⟩

/-- **Reading the input.** Reads the input symbol at the address in `adr` and pushes its code
(presence bit on top) onto `ra`. -/
def rdI : Cmd (CountReg ⊕ InstReg) NLOracle Empty := .call .read (.inr .adr) (.inr .ra)

/-- **Writing the initial code** into `a1`. -/
noncomputable def initI (M : MultiTapeNTM k Bool State) : Cmd (CountReg ⊕ InstReg) NLOracle Empty :=
  initCode M (.inr .ru) (.inl .a1) instScratch

/-- **The edge test** on the codes in `a1` and `a2`: pushes `false` onto `g` if either code is
invalid, and the result of the one-step test otherwise. -/
noncomputable def stepI (M : MultiTapeNTM k Bool State) : Cmd (CountReg ⊕ InstReg) NLOracle Empty :=
  validTest k State (.inl .a1) (.inr .nr) (.inr .vf) instScratch ;;
    .ifh (.inr .vf) .skip (.pop (.inr .vf) ;; .push (.inl .g) false)
      (.pop (.inr .vf) ;; validTest k State (.inl .a2) (.inr .nr) (.inr .vf) instScratch ;;
        .ifh (.inr .vf) .skip (.pop (.inr .vf) ;; .push (.inl .g) false)
          (.pop (.inr .vf) ;;
            stepTest M rdI (.inl .a1) (.inl .a2) (.inr .nr) (.inr .adr) (.inr .ra)
                (.inl .g) instScratch))

/-- **The acceptance test** on the code in `a1`. -/
noncomputable def accI (k : ℕ) (State : Type) [Fintype State] [DecidableEq State] :
    Cmd (CountReg ⊕ InstReg) NLOracle Empty :=
  validTest k State (.inl .a1) (.inr .nr) (.inr .vf) instScratch ;;
    .ifh (.inr .vf) .skip (.pop (.inr .vf) ;; .push (.inl .g) false)
      (.pop (.inr .vf) ;; accTest k State (.inl .a1) (.inl .g) instScratch)

-- **The numeral of $n + 1$ fits its width.**
private theorem succ_lt_two_pow_size (n : ℕ) : n + 1 < 2 ^ (Nat.size n + 1) := by
  have := Nat.lt_size_self n
  rw [pow_succ]; omega

variable {M : MultiTapeNTM k Bool State} {x : List Bool} {C B L : ℕ}

/-- **Bounds of the instantiation.** For the radius $S$ = `radius C |x|`: `PosFits |x| S`, the
routine bound `rB k State S` is at most $B$, $L + 4 \le B$ and $64 \le B$. -/
structure InstBounds (M : MultiTapeNTM k Bool State) (x : List Bool) (C B L : ℕ) : Prop where
  /-- Input head positions fit. -/
  hP : PosFits x.length (radius C x.length)
  /-- The routine bound. -/
  hrB : rB k State (radius C x.length) ≤ B
  /-- The register bound. -/
  hLB : L + 4 ≤ B
  /-- The nesting. -/
  hB : 64 ≤ B

/-- Admissible states of the instantiation. -/
abbrev InstAdmissible (k : ℕ) (State : Type) [Fintype State] (x : List Bool) (C L : ℕ)
    (s : Regs (CountReg ⊕ InstReg)) : Prop :=
  Admissible (width k State (radius C x.length)) L (sctx C x.length) s

omit [DecidableEq State] in
-- **Admissible states have clean scratch registers.**
private theorem instAdmissible_clean {s : Regs (CountReg ⊕ InstReg)}
    (hs : InstAdmissible k State x C L s) : instScratch.Clean s := by
  intro r hr
  simp only [instScratch, Scr.regs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs.cx, sctx]

-- **Runs of `initI`.** From an admissible state with `a1` empty, the runs of `initI M` end
-- exactly in the state with the code of the initial window configuration, as a numeral, in `a1`.
omit [DecidableEq State] in
theorem exec_initI_iff (I : InstBounds M x C B L) {n : ℕ} (hn : n ≤ 40) {s : Regs
    (CountReg ⊕ InstReg)}
    (hs : InstAdmissible k State x C L s) (ha1 : s (.inl .a1) = []) (s' : Regs
        (CountReg ⊕ InstReg)) :
    Exec Empty.elim (nlRet x) B n (initI M) s s' ↔
      s' = update s (.inl .a1) (bin (width k State (radius C x.length))
        (codeValue (code (winInit M x.length (radius C x.length))))) := by
  have := I.hB; have := I.hLB
  have hfwd := exec_initCode (body := Empty.elim) (Ret := nlRet x) (B := B) (n := n) M x
    (S := radius C x.length) (z := instScratch) (ru := .inr .ru) (u := .inl .a1) (by decide)
    (instAdmissible_clean hs) (by simp [hs.cx, sctx, ruler]) ha1 (by omega) (hs.frm.bdB
        (by omega)) I.hrB
  have e : bin (width k State (radius C x.length)) (codeValue (code (winInit M x.length
      (radius C x.length)))) =
      code (winInit M x.length (radius C x.length)) := by
    simpa using (codeValue_spec (code (winInit M x.length (radius C x.length)))).2
  rw [e]
  exact ⟨fun h => (Cslib.Complexity.ConfigGraph.Exec.det (noCall_initCode _ _ _ _) hfwd h).symm,
    fun h => h ▸ hfwd⟩

omit [DecidableEq State] in
private theorem exec_validI_iff (I : InstBounds M x C B L) {n : ℕ} (hn : n ≤ 41) {s : Regs
    (CountReg ⊕ InstReg)}
    {rr : CountReg} (hu : rr = .a1 ∨ rr = .a2) (hBs : Bd B s) (hz : instScratch.Clean s)
    (hnr : s (.inr .nr) = bin (Nat.size x.length + 1) (x.length + 1))
    (hlen : (s (.inl rr)).length = width k State (radius C x.length))
    (hvf : s (.inr .vf) = []) (s' : Regs (CountReg ⊕ InstReg)) :
    Exec Empty.elim (nlRet x) B n (validTest k State (.inl rr) (.inr .nr)
        (.inr .vf) instScratch) s s' ↔
      s' = update s (.inr .vf)
        [decide (Valid k State x.length (radius C x.length) (s (.inl rr)))] := by
  have := I.hB
  have hfwd := exec_validTest (body := Empty.elim) (Ret := nlRet x) (B := B) (n := n)
    (k := k) (State := State) (m := x.length) (S := radius C x.length) (z := instScratch)
    (u := .inl rr) (nr := .inr .nr) (res := .inr .vf)
    (by rcases hu with rfl | rfl <;> decide) hz I.hP hlen hnr
    (succ_lt_two_pow_size _) (by omega) hBs I.hrB (by rw [hvf]; simp; omega)
  rw [hvf] at hfwd
  exact ⟨fun h => (Cslib.Complexity.ConfigGraph.Exec.det (noCall_validTest _ _ _ _) hfwd h).symm,
    fun h => h ▸ hfwd⟩

private theorem exec_rdI_iff {n : ℕ} (hn : n + 2 ≤ B) {t₀ : Regs (CountReg ⊕ InstReg)}
    (hBs : Bd B t₀)
    {p S : ℕ} (hp : p < 2 ^ (2 * S + 1)) (hadr : t₀ (.inr .adr) = bin (2 * S + 1) p)
    (hra : t₀ (.inr .ra) = []) (t' : Regs (CountReg ⊕ InstReg)) :
    Exec Empty.elim (nlRet x) B n rdI t₀ t' ↔
      t' = update t₀ (.inr .ra) (optBits (inputTapeAt x p)) := by
  have hsym : symBits (inputTapeAt x (addrVal (t₀ (.inr .adr)))) ++ t₀ (.inr .ra) =
      optBits (inputTapeAt x p) := by
    rw [hadr, Cslib.Complexity.RegProgNL.addrVal_bin, Nat.mod_eq_of_lt hp, hra, List.append_nil]
    cases inputTapeAt x p <;> rfl
  have ho : (optBits (inputTapeAt x p)).length = 2 := by cases inputTapeAt x p <;> rfl
  rw [rdI, Cslib.Complexity.RegProgNL.exec_read_iff, hsym]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  subst h
  exact ⟨by omega, hBs.update _ (by simp [ho]; omega)⟩

private theorem exec_rdI {n : ℕ} (hn : n + 2 ≤ B) {t₀ : Regs (CountReg ⊕ InstReg)} (hBs : Bd B t₀)
    {p S : ℕ} (hp : p < 2 ^ (2 * S + 1)) (hadr : t₀ (.inr .adr) = bin (2 * S + 1) p)
    (hra : t₀ (.inr .ra) = []) :
    Exec Empty.elim (nlRet x) B n rdI t₀ (update t₀ (.inr .ra) (optBits (inputTapeAt x p))) :=
  (exec_rdI_iff hn hBs hp hadr hra _).2 rfl

-- **Runs of `stepI`.** From an admissible state with the numerals of $a$ and $b$ in `a1` and
-- `a2` and `g` empty, the runs of `stepI M` end exactly in the state with `codeEdge M x S w a b`
-- pushed onto `g`.
theorem exec_stepI_iff (I : InstBounds M x C B L) {S w : ℕ} (hS : S = radius C x.length)
    (hw : w = width k State S) {n : ℕ} (hn : n ≤ 40) {s : Regs (CountReg ⊕ InstReg)}
    (hs : InstAdmissible k State x C L s) {a b : ℕ}
    (ha1 : s (.inl .a1) = bin w a) (ha2 : s (.inl .a2) = bin w b) (hg : s (.inl .g) = [])
    (s' : Regs (CountReg ⊕ InstReg)) :
    Exec Empty.elim (nlRet x) B n (stepI M) s s' ↔ s' = update s (.inl .g)
        [codeEdge M x S w a b] := by
  subst hS hw
  have := I.hB; have := I.hLB
  have hBs : Bd B s := hs.frm.bdB (by omega)
  have hz := instAdmissible_clean hs
  have hnr : s (.inr .nr) = bin (Nat.size x.length + 1) (x.length + 1) := by simp [hs.cx, sctx]
  have hvf : s (.inr .vf) = [] := by simp [hs.cx, sctx]
  have hadr : s (.inr .adr) = [] := by simp [hs.cx, sctx]
  have hra : s (.inr .ra) = [] := by simp [hs.cx, sctx]
  have hru : (2 * radius C x.length + 1) ≤ L := by
    have := hs.frm.bd (.inr .ru); simp [hs.cx, sctx] at this; omega
  have hpop : ∀ m ≤ 41, ∀ (bv : Bool) t, Exec Empty.elim (nlRet x) B m (.pop (.inr .vf))
      (update s (.inr .vf) [bv]) t ↔ t = s := by
    intro m hm bv t
    rw [exec_pop_iff, update_self, update_idem, List.tail_cons, update_eq_self_of hvf]
    exact ⟨fun h => h.2, fun h => ⟨⟨by omega, hBs.update _ (by simp; omega)⟩, h⟩⟩
  have hpush : ∀ t, Exec Empty.elim (nlRet x) B n (.push (.inl .g) false) s t ↔
      t = update s (.inl .g) [false] := by
    intro t
    rw [exec_push_iff, hg]
    exact ⟨fun h => h.2, fun h => ⟨⟨by omega, hBs.update _ (by simp; omega)⟩, h⟩⟩
  rw [stepI, exec_seq_of_det (fun t => exec_validI_iff I (by omega) (Or.inl rfl) hBs hz hnr
    (by rw [ha1, length_bin]) hvf t), exec_ifh_iff, update_self]
  by_cases hva : Valid k State x.length (radius C x.length)
      (bin (width k State (radius C x.length)) a)
  · obtain ⟨c, hdc, hcc⟩ := decode_of_valid hva
    simp only [ha1, hva, decide_true, List.head?_cons, pick]
    rw [exec_seq_of_det (hpop (n + 1) (by omega) true)]
    rw [exec_seq_of_det (fun t => exec_validI_iff I (by omega) (Or.inr rfl) hBs hz hnr
      (by rw [ha2, length_bin]) hvf t), exec_ifh_iff, update_self]
    by_cases hvb : Valid k State x.length (radius C x.length)
        (bin (width k State (radius C x.length)) b)
    · obtain ⟨c', hdc', hcc'⟩ := decode_of_valid hvb
      simp only [ha2, hvb, decide_true, List.head?_cons, pick]
      rw [exec_seq_of_det (hpop (n + 1) (by omega) true)]
      have hG : codeEdge M x (radius C x.length) (width k State (radius C x.length)) a b =
          decide (WStep M x c c') := by simp only [codeEdge, hdc, hdc']
      rw [hG]
      have hp : c.inputPos.val < 2 ^ (2 * radius C x.length + 1) := by
        have := c.inputPos.isLt; have := I.hP; unfold PosFits at this; omega
      have hBt : Bd B (update s (.inr .adr) (bin (2 * radius C x.length + 1) c.inputPos.val)) :=
        hBs.update _ (by simp; omega)
      have hrd := exec_rdI (x := x) (n := n + 1) (by omega) hBt hp (by rw [update_self])
        (by simp [hra])
      have hrd' := fun t' => (exec_rdI_iff (x := x) (n := n + 1) (by omega) hBt hp
        (by rw [update_self]) (by simp [hra]) t').1
      have hu : s (.inl .a1) = code c := by rw [ha1, hcc]
      have hv : s (.inl .a2) = code c' := by rw [ha2, hcc']
      constructor
      · intro h
        have := stepTest_inv M x (z := instScratch) (u := .inl .a1) (v := .inl .a2) (nr := .inr .nr)
          (adr := .inr .adr) (a := .inr .ra) (res := .inl .g) (rd := rdI) (by decide) hz I.hP hu hv
          hnr (succ_lt_two_pow_size _)
          hadr hra (by omega) hBs I.hrB (by rw [hg]; simp; omega) hrd' h
        rw [this, hg]
      · rintro rfl
        have := exec_stepTest M x (z := instScratch) (u := .inl .a1) (v := .inl .a2)
            (nr := .inr .nr)
          (adr := .inr .adr) (a := .inr .ra) (res := .inl .g) (rd := rdI) (by decide) hz I.hP hu hv
          hnr
          (succ_lt_two_pow_size _) hadr hra (by omega) hBs I.hrB (by rw [hg]; simp; omega) hrd
        rwa [hg] at this
    · simp only [ha2, hvb, decide_false, List.head?_cons, pick]
      rw [exec_seq_of_det (hpop (n + 1) (by omega) false), hpush]
      simp only [codeEdge, hdc, decode_of_not_valid hvb]
  · simp only [ha1, hva, decide_false, List.head?_cons, pick]
    rw [exec_seq_of_det (hpop (n + 1) (by omega) false), hpush]
    simp only [codeEdge, decode_of_not_valid hva]

-- **Runs of `accI`.** From an admissible state with the numeral of $a$ in `a1` and `g` empty,
-- the runs of `accI k State` end exactly in the state with `codeAccepts k State |x| S w a` pushed
-- onto `g`.
theorem exec_accI_iff (I : InstBounds M x C B L) {S w : ℕ} (hS : S = radius C x.length)
    (hw : w = width k State S) {n : ℕ} (hn : n ≤ 40) {s : Regs (CountReg ⊕ InstReg)}
    (hs : InstAdmissible k State x C L s) {a : ℕ} (ha1 : s (.inl .a1) = bin w a)
    (hg : s (.inl .g) = []) (s' : Regs (CountReg ⊕ InstReg)) :
    Exec Empty.elim (nlRet x) B n (accI k State) s s' ↔
      s' = update s (.inl .g) [codeAccepts k State x.length S w a] := by
  subst hS hw
  have := I.hB; have := I.hLB
  have hBs : Bd B s := hs.frm.bdB (by omega)
  have hz := instAdmissible_clean hs
  have hnr : s (.inr .nr) = bin (Nat.size x.length + 1) (x.length + 1) := by simp [hs.cx, sctx]
  have hvf : s (.inr .vf) = [] := by simp [hs.cx, sctx]
  have hpop : ∀ (bv : Bool) t, Exec Empty.elim (nlRet x) B (n + 1) (.pop (.inr .vf))
      (update s (.inr .vf) [bv]) t ↔ t = s := by
    intro bv t
    rw [exec_pop_iff, update_self, update_idem, List.tail_cons, update_eq_self_of hvf]
    exact ⟨fun h => h.2, fun h => ⟨⟨by omega, hBs.update _ (by simp; omega)⟩, h⟩⟩
  rw [accI, exec_seq_of_det (fun t => exec_validI_iff I (by omega) (Or.inl rfl) hBs hz hnr
    (by rw [ha1, length_bin]) hvf t), exec_ifh_iff, update_self]
  by_cases hva : Valid k State x.length (radius C x.length)
      (bin (width k State (radius C x.length)) a)
  · obtain ⟨c, hdc, hcc⟩ := decode_of_valid hva
    simp only [ha1, hva, decide_true, List.head?_cons, pick]
    rw [exec_seq_of_det (hpop true)]
    have hA : codeAccepts k State x.length (radius C x.length) (width k State
        (radius C x.length)) a =
        decide (winAccepts c) := by simp only [codeAccepts, hdc]
    rw [hA]
    have hfwd := exec_accTest (body := Empty.elim) (Ret := nlRet x) (B := B) (n := n)
      (k := k) (State := State) (c := c) (u := .inl .a1) (res := .inl .g) (z := instScratch)
          (by decide)
      hz (by rw [ha1, hcc]) (by omega) hBs I.hrB (by rw [hg]; simp; omega)
    rw [hg] at hfwd
    exact ⟨fun h => (Cslib.Complexity.ConfigGraph.Exec.det (noCall_accTest _ _ _) hfwd h).symm,
      fun h => h ▸ hfwd⟩
  · simp only [ha1, hva, decide_false, List.head?_cons, pick]
    rw [exec_seq_of_det (hpop false), exec_push_iff, hg]
    simp only [codeAccepts, decode_of_not_valid hva]
    exact ⟨fun h => h.2, fun h => ⟨⟨by omega, hBs.update _ (by simp; omega)⟩, h⟩⟩

end routines

/-! ### Assembly -/

/-- The named registers are finitely many. -/
instance instFintypeCountReg : Fintype CountReg where
  elems := {.W, .one, .zero1, .top, .oneW, .zW, .c, .i, .c2, .v, .mv, .u, .mu, .k, .fl, .j, .res,
    .a1, .a2, .g, .gi, .gv, .gu, .gp, .x1, .x2, .y, .t1, .t2, .t3}
  complete := fun r => by cases r <;> simp

/-- The client registers are finitely many. -/
instance instFintypeInstReg : Fintype InstReg where
  elems := {.ru, .nr, .adr, .ra, .rq, .vf, .st, .tA, .tB, .tC, .out, .d1, .d2, .pP, .pq, .pU, .pS,
    .pT, .pc, .po, .py}
  complete := fun r => by cases r <;> simp

section assembly

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]

/-- **The graph of window configurations, presented by routines.** For the input $x$, the
radius $S$ = `radius C |x|`, codes of width `width k State S`, the routines `setupC`, `initI`,
`stepI`, `accI`, the edge test `codeEdge`, the start node the value of the code of the initial
window configuration, and the acceptance test `codeAccepts`. -/
noncomputable def presI (M : MultiTapeNTM k Bool State) (C : ℕ) (x : List Bool) (B L : ℕ)
    (I : InstBounds M x C B L) (hL1 : width k State (radius C x.length) + 1 ≤ L)
    (hctx : ∀ q, (sctx C x.length q).length ≤ L)
    (hsB : 100 + 4 * (rowW k State + 1) * (2 * radius C x.length + 2) +
      4 * (Nat.size x.length + 1) ≤ B)
    (hw1 : 1 ≤ width k State (radius C x.length)) :
    PresentedGraph (Empty.elim : Empty → Cmd (CountReg ⊕ InstReg) NLOracle Empty) (nlRet x) B where
  jg := .guess
  w := width k State (radius C x.length)
  L := L
  ctx := sctx C x.length
  G := codeEdge M x (radius C x.length) (width k State (radius C x.length))
  k0 := codeValue (code (winInit M x.length (radius C x.length)))
  A := codeAccepts k State x.length (radius C x.length) (width k State (radius C x.length))
  setupC := setupC C (rowW k State)
  initC := initI M
  stepC := stepI M
  accC := accI k State
  hg := fun q o => by
    change o.length = 1 ↔ _
    constructor
    · intro h
      match o, h with
      | [b], _ => exact ⟨b, rfl⟩
    · rintro ⟨b, rfl⟩; rfl
  hw := hw1
  hwL := hL1
  hLB := I.hLB
  hB := I.hB
  hctx := hctx
  hk0 := by simpa using (codeValue_spec (code (winInit M x.length (radius C x.length)))).1
  hsetup := exec_setupC_iff x hsB
  hinit := fun _ hn _ hs ha1 s' => exec_initI_iff I hn hs ha1 s'
  hstep := fun _ hn _ _ _ hs _ _ ha1 ha2 hg s' => exec_stepI_iff I rfl rfl hn hs ha1 ha2 hg s'
  hacc := fun _ hn _ _ hs _ ha1 hg s' => exec_accI_iff I rfl rfl hn hs ha1 hg s'

-- **The bounds of the instantiation.** With $\ell = \lfloor \log_2 (n + 1) \rfloor + 1$ and
-- $S$ = `radius C n`, the bound $K \ell$ dominates $164 + 8(r + 1)(2S + 2) + R_0 (2S + 2)$ for
-- $K = 164 + 8(r + 1)(4C + 2) + R_0 (4C + 2)$.
private theorem inst_bounds (C r R0 n : ℕ) :
    164 + 8 * ((r + 1) * (2 * radius C n + 2)) + R0 * (2 * radius C n + 2) ≤
      (164 + 8 * (r + 1) * (4 * C + 2) + R0 * (4 * C + 2)) * (Nat.log 2 (n + 1) + 1) := by
  have hsz : Nat.size n ≤ Nat.log 2 (n + 1) + 1 :=
    Nat.size_le.2 (lt_trans (Nat.lt_succ_self n) (Nat.lt_pow_succ_log_self (by norm_num) _))
  set ℓ := Nat.log 2 (n + 1) + 1 with hℓ
  have h1 : 1 ≤ ℓ := by omega
  have hA : 2 * radius C n + 2 ≤ (4 * C + 2) * ℓ := by
    unfold radius
    nlinarith [Nat.mul_le_mul_left C hsz, Nat.le_mul_of_pos_right C h1]
  have h2 := Nat.mul_le_mul_left (r + 1) hA
  have h3 := Nat.mul_le_mul_left R0 hA
  nlinarith [h2, h3]

/-- **Nondeterministic logarithmic space is closed under complement.** If the decision problem
$L$ is in NL, so is its complement $L^c$, the decision problem that is true exactly where $L$ is
false.

Source: N. Immerman, "Nondeterministic space is closed under complementation", SIAM Journal on
Computing 17 (1988), 935-938; R. Szelepcsenyi, "The method of forced enumeration for
nondeterministic automata", Acta Informatica 26 (1988), 279-284. -/
theorem compl_mem_NL {L : MetaMathlibExt.ComplexityTheory.DecisionProblem}
    (hL : L ∈ Cslib.Complexity.Classes.NL) : Lᶜ ∈ Cslib.Complexity.Classes.NL := by
  obtain ⟨c, c₁, c₂, k, State, hfin, M, hM⟩ := hL
  classical
  let _ : Fintype State := Fintype.ofFinite State
  set C := c₁ * c + c₂ + 1 with hC
  set r := rowW k State with hr
  set R0 := rK k State with hR0
  set K := 164 + 8 * (r + 1) * (4 * C + 2) + R0 * (4 * C + 2) with hK
  have hr1 : 1 ≤ r := Fintype.card_pos
  have hsize : ∀ n : ℕ, Nat.log 2 (n + 1) ≤ Nat.size n := fun n =>
    Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) (succ_lt_two_pow_size n))
  have hszS : ∀ n : ℕ, Nat.size n + 1 ≤ radius C n := fun n => by
    unfold radius; nlinarith [Nat.le_mul_of_pos_left (Nat.size n) (show 0 < C by omega)]
  -- the data for an input
  have hbig : ∀ x : List Bool, 164 + 8 * ((r + 1) * (2 * radius C x.length + 2)) +
      R0 * (2 * radius C x.length + 2) ≤ K * (Nat.log 2 (x.length + 1) + 1) := fun x =>
    inst_bounds C r R0 x.length
  have hI : ∀ x : List Bool, InstBounds M x C (K * (Nat.log 2 (x.length + 1) + 1))
      ((r + 1) * (2 * radius C x.length + 2)) := fun x => by
    have := hbig x
    refine ⟨Cslib.Complexity.ConfigGraph.posFits_of_log_le ?_, ?_, by omega, by omega⟩
    · have := hsize x.length; have := hszS x.length; omega
    · change R0 * (2 * radius C x.length + 2) ≤ _
      omega
  have hL1 : ∀ x : List Bool, width k State (radius C x.length) + 1 ≤
      (r + 1) * (2 * radius C x.length + 2) := fun x => by
    change r * (2 * radius C x.length + 1) + 1 ≤ _
    nlinarith
  have hctx : ∀ x : List Bool, ∀ q, (sctx C x.length q).length ≤
      (r + 1) * (2 * radius C x.length + 2) := fun x q => by
    have h2 : 2 * radius C x.length + 2 ≤ (r + 1) * (2 * radius C x.length + 2) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have := hszS x.length
    cases q <;> simp [sctx] <;> omega
  have hsB : ∀ x : List Bool, 100 + 4 * (rowW k State + 1) * (2 * radius C x.length + 2) +
      4 * (Nat.size x.length + 1) ≤ K * (Nat.log 2 (x.length + 1) + 1) := fun x => by
    have := hbig x
    have := hszS x.length
    have h2 : 2 * radius C x.length + 2 ≤ (r + 1) * (2 * radius C x.length + 2) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have e : 4 * (rowW k State + 1) * (2 * radius C x.length + 2) =
        4 * ((r + 1) * (2 * radius C x.length + 2)) := by rw [hr]; ring
    omega
  have hw1 : ∀ x : List Bool, 1 ≤ width k State (radius C x.length) := fun x =>
    Nat.mul_pos hr1 (by omega)
  let HH : (x : List Bool) → PresentedGraph (Empty.elim : Empty → Cmd
      (CountReg ⊕ InstReg) NLOracle Empty)
      (nlRet x) (K * (Nat.log 2 (x.length + 1) + 1)) := fun x =>
    presI M C x _ _ (hI x) (hL1 x) (hctx x) (hsB x) (hw1 x)
  refine mem_NL_of_exec (R := CountReg ⊕ InstReg) (P := Empty)
    ⟨Empty.elim, (HH []).prog, .inl .W, .inl .res⟩ K Lᶜ (fun x => ?_)
  change _ ↔ ∃ s', Exec Empty.elim (nlRet x) (K * (Nat.log 2 (x.length + 1) + 1)) 0 (HH x).prog
    (fun _ => []) s' ∧ (s' (.inl .res)).head? = some true
  rw [(HH x).accepts_iff]
  have hS : c₁ * (c * Nat.log 2 (x.length + 1) + c) + c₂ ≤ radius C x.length := by
    have h1 := hsize x.length
    have h2 : c₁ * c * Nat.log 2 (x.length + 1) ≤ C * Nat.size x.length :=
      Nat.mul_le_mul (by omega) h1
    unfold radius
    nlinarith
  have e3 := mem_iff_reach hM (x := x) hS
  have e2 := reach_codes_iff (M := M) (x := x) (hI x).hP
  refine Iff.trans ?_ (Iff.not e2).symm
  refine Iff.trans ?_ (Iff.not e3)
  change (Lᶜ) x = true ↔ ¬ (L x = true)
  rw [Pi.compl_apply]
  cases L x <;> decide

end assembly

end Cslib.Complexity.Immerman
