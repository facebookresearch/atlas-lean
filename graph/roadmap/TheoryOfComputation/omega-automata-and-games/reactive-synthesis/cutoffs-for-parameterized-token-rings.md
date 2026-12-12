# Cutoffs for parameterized token rings

In a unidirectional ring of isomorphic processes that pass a token, an indexed CTL$^*$ property without the next-time operator, of one of four forms, holds in every ring of size at least $c$ exactly when it holds in the ring of size $c$, where $c$ is $2$, $3$, $4$ or $5$ depending on the form (Emerson and Namjoshi).

**Model (Sections 2 and 3 of the source).** A *labelled transition system* (LTS) has a nonempty set of states, an action alphabet containing a silent action $\tau$, a transition relation labelled by actions, a labelling of states, and a set of initial states (Definition 1); formulas are interpreted over LTSs whose state labels are sets of atomic propositions (Section 2.5). A *template* process $T$ is an LTS whose actions are divided into token-transfer actions $\mathit{snd}$ (send) and $\mathit{rcv}$ (receive) and other actions $\Sigma$, of which some are enabled only when the process holds the token and the others may be enabled without it. The source requires that the first action outside $\Sigma$ executed from the initial state is a $\mathit{rcv}$ action, and that every $\mathit{rcv}$ action is eventually followed by a $\mathit{snd}$ action, which $T$ "may satisfy … by construction, or under some local fairness assumption". The process $K_i$ is $T$ with its states, actions and labels indexed by $i$. The ring of size $n$ is the parallel composition of LTSs (Section 2.3)

$$
\mathit{Ring}_n = K_0 \parallel K_1 \parallel \dots \parallel K_{n-1} \parallel D_n,
$$

where $D_n$ is the initial token distribution process, which synchronizes initially with a nondeterministically chosen $K_i$ to pass it the token, and where, in the source's words, "for each composition $K_i \parallel K_{i+1}$, the synchronized actions are $\mathit{snd}_{i+1}$ and $\mathit{rcv}_{i+1}$", with all arithmetic on indices modulo $n$. Let $M_n$ be the LTS of $\mathit{Ring}_n$ and $q^0_n$ its start state.

**Logic (Section 2.5).** $\mathrm{CTL}^*_\Sigma$ is [CTL$^*$](../../../Logic/temporal-logic/ctl/ctl-state-and-path-formulas/state-formula.md) interpreted over LTSs, with an additional operator $\mathsf{X}^a_s$ for each visible action $a$: a full path satisfies $\mathsf{X}^a_s f$ when, after finitely many silent actions, its next action is $a$ and $f$ holds from the state that follows. $\mathrm{CTL}^*_\Sigma \setminus \mathsf{X}$ is obtained by leaving out the next-time operator $\mathsf{X}_s$ while keeping the operators $\mathsf{X}^a_s$; the source calls this logic insensitive to stuttering, the repetition of the same state or of unobservable actions. For a tuple $\vec\imath$ of index variables, $g(\vec\imath)$ denotes a formula in which every proposition and action is indexed by one of the variables of $\vec\imath$ (Section 1). In the ring of size $n$ the quantified indices range over $\{0, \dots, n-1\}$.

**Theorem (Emerson and Namjoshi).** Let $g$ be a formula of $\mathrm{CTL}^*_\Sigma \setminus \mathsf{X}$.

1. If $f = \forall i\ g(i)$, where $g(i)$ refers only to propositions indexed by $i$, then for every $n \ge 2$, $M_n, q^0_n \models f$ if and only if $M_2, q^0_2 \models f$ (Theorem 3).
2. If $f = \forall i\ g(i, i+1)$, then for every $n \ge 3$, $M_n, q^0_n \models f$ if and only if $M_3, q^0_3 \models f$ (Theorem 4).
3. If $f = \forall i, j : i \neq j\ g(i, j)$, then for every $n \ge 4$, $M_n, q^0_n \models f$ if and only if $M_4, q^0_4 \models f$ (Theorem 6).
4. If $f = \forall i, j : i \neq j\ g(i, i+1, j)$, then for every $n \ge 5$, $M_n, q^0_n \models f$ if and only if $M_5, q^0_5 \models f$ (Theorem 7).

## Depends on

- [State formulas of CTL$^{\ast}$](../../../Logic/temporal-logic/ctl/ctl-state-and-path-formulas/state-formula.md)

## Proof depends on

None.

## Expansion

The source proves the four statements in Section 4, with the longer proofs in its Appendix. It first uses the rotational symmetry of the ring: for an LTS of $n$ isomorphic processes whose automorphisms include the rotations of the ring and whose start state is symmetric, $\forall i\ g(i)$ holds exactly when $g(0)$ does (Lemma 1), and the other three forms reduce in the same way to instances with index $0$ (Lemmas 2, 3 and 4). It then compares rings of different sizes using two notions. The *LTS projection* $M_n|_I$ (Section 2.4) keeps the processes indexed by a set $I$ and makes the actions of the others silent. A *block bisimulation* (Section 2.6, Definition 3) is a bisimulation up to stuttering that may rename indexed propositions and actions, and it preserves $\mathrm{CTL}^*_\Sigma \setminus \mathsf{X}$ formulas up to that renaming (Theorem 1, proved in Appendix 7.3). The Reduction Theorem (Theorem 2, proved in Appendix 7.1) says that $M_n|_I$ and $M_k|_J$ are block bisimilar whenever a bijection $h : I \to J$ preserves the order of indices and, for every two indices $i, j \in I$, whether the clockwise segment strictly between $i$ and $j$ is empty. Theorem 5 applies it to the pairs $(0, j)$ of a ring of size at least $4$, and Theorems 3, 4, 6 and 7 follow.

A complete expansion adds pages for LTS composition and projection, for $\mathrm{CTL}^*_\Sigma \setminus \mathsf{X}$ and its invariance under block bisimulation (Theorem 1), for the symmetry lemmas (Lemmas 1 to 4), for the Reduction Theorem (Theorem 2) and for Theorem 5.

## Remarks

The source's claims beyond the statement above. Section 1: "Similar results for other quantifier combinations may be derived by the application of our proof techniques." Section 7: "In addition, the result holds even if the transition graph of the template process is not finite, provided that it is finite-branching." Section 7, on the conference version: "The more general indexed CTL\*\X is catered for here, instead of the flat logic amounting to LTL\X there."

Jacobs and Bloem restate the theorem, citing the source, for their synthesis model of [token rings](token-rings-and-isomorphic-and-parameterized-rea.md), and give no proof of the restatement. Their Theorem 3.2: "Let $\Pi_R$ be a parameterized token ring, $\mathcal{T}$ an implementation of the isomorphic system processes that ensures fair token passing, and $\Phi$ a parameterized specification. Then a) If $\Phi = \forall i.~ \varphi(i)$, then $\Pi_R,\mathcal{T} \models \Phi \iff$ For $1 \leq k \leq 2$: $\Pi_R(k), \mathcal{T} \models \bigwedge_{1 \leq i \leq k} \varphi(i)$. b) If $\Phi = \forall i.~ \varphi(i,i+1)$, then $\Pi_R,\mathcal{T} \models \Phi \iff$ For $1 \leq k \leq 3$: $\Pi_R(k),\mathcal{T} \models \bigwedge_{1 \leq i \leq k} \varphi(i,i+1)$. c) If $\Phi = \forall i \neq j.~ \varphi(i,j)$, then $\Pi_R,\mathcal{T} \models \Phi \iff$ For $1 \leq k \leq 4$: $\Pi_R(k),\mathcal{T} \models \bigwedge_{1 \leq i,j \leq k,\ i \neq j} \varphi(i,j)$. d) If $\Phi = \forall i \neq j.~ \varphi(i,i+1,j)$, then $\Pi_R,\mathcal{T} \models \Phi \iff$ For $1 \leq k \leq 5$: $\Pi_R(k),\mathcal{T} \models \bigwedge_{1 \leq i,j \leq k,\ i \neq j} \varphi(i,i+1,j)$." Its footnote: "Actually, the result by Emerson and Namjoshi is for CTL\*\X, but for synthesis we only consider the fragment LTL\X." Corollary 3.3: "For a given parameterized token ring $\Pi_R$ and parametric specification $\Phi$, parameterized synthesis can be reduced to isomorphic synthesis in rings of size up to $2$ (3, 4, 5) for specifications of type a) (b, c, d, respectively)." Section 4.2: "A precondition of Theorem 3.2 is that the implementation needs to ensure fair token-passing."

## Sources

- E. A. Emerson and K. S. Namjoshi, "On reasoning about rings", *International Journal of Foundations of Computer Science* 14(4), 2003, 527–549, doi:[10.1142/S0129054103001881](https://doi.org/10.1142/S0129054103001881); read in the [authors' copy](https://kedar-namjoshi.github.io/papers/Emerson-Namjoshi-IJFCS-2003.pdf): Sections 1 and 2 (Definitions 1 to 3, LTS composition in Section 2.3, LTS projection in Section 2.4, $\mathrm{CTL}^*_\Sigma$ in Section 2.5, block bisimulation and Theorem 1 in Section 2.6), the system model of Section 3, Theorems 2 to 7 and Lemmas 1 to 4 of Section 4, Section 7, and the proofs of Theorems 1 and 2 in the Appendix. A preliminary version is "Reasoning about rings", POPL 1995, 85–94.
- S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version arXiv:1401.3588v2: Theorem 3.2 with its footnote, Corollary 3.3, and the paragraph "Fairness of Scheduling and Token Passing" of Section 4.2, quoted above.
