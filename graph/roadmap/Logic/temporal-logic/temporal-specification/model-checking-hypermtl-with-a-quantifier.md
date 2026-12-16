# Asynchronous model checking of HyperMTL with a quantifier alternation is undecidable

For HyperMTL, the extension of metric temporal logic by quantifiers over timed traces, deciding whether the timed language of a timed automaton satisfies a closed formula with one quantifier alternation is undecidable in the asynchronous semantics.

**Setting.** Use the asynchronous mode of the [finite timed HyperMTL model-checking judgment](finite-timed-hypermtl-model-checking.md). The quantifiers range over all traces accepted by the input automaton; a universally quantified trace need not share timestamps with a previously chosen trace.

**Theorem (Ho, Zhou and Jones).** In the asynchronous semantics, model checking is undecidable both for closed $\exists^*\forall^*$-HyperMTL formulas and for closed $\forall^*\exists^*$-HyperMTL formulas: no algorithm decides, given a timed automaton $\mathcal A$ and a closed formula $\phi$ of the fragment, whether $[\![\mathcal A]\!]$ satisfies $\phi$ (Theorem 13 of the source).

## Remarks

*Restrictions from the proof.* They come from the proof in the source, the second only as a sketch and the one-clock translation by citation, and are not part of the numbered theorem. For the $\exists^*\forall^*$ fragment the reduction uses the fixed prefix $\exists\pi_a\,\forall\pi_b$, in either of two placements of the timing:
- The model is a deterministic untimed finite automaton, and the quantifier-free part is a deterministic specification translatable into a deterministic timed automaton with one clock.
- The timing is moved into the model, and the quantifier-free part is untimed; the source only sketches this in the last paragraph of the proof.

The text before Theorem 13 summarises this as undecidability even when model and specification are both deterministic and only one of them uses a single clock. The theorem does not claim more than the two fragments. The source's motivating examples (an AND gate, noninterference) are illustrations, not restrictions of the theorem.

*Commentary, not part of this target.*
- Model checking is decidable without quantifier alternation (Theorem 12 of the source).
- It is decidable when both the model and the specification are untimed (Proposition 17); so the reduction needs timing in the model or in the specification.
- It is decidable for full HyperMTL when the time domain is $[0,N)$ for a given positive integer $N$ (Proposition 20).
- Satisfiability is a different problem: it is decidable for formulas without a $\forall\exists$ pattern and undecidable for $\forall\exists$-HyperMTL (Lemma 10 and Theorem 11).
- The synchronous semantics is treated on [Synchronous one-clock model checking with an existential trace followed by two universal traces](synchronous-model-checking-hypermtl-with-a-one-clock-model.md) and [Synchronous model checking of HyperMTL with an untimed model and a metric-interval-automaton specification](synchronous-model-checking-hypermtl-with-an-untimed-model.md).

## Depends on

- [Model checking a finite timed automaton against HyperMTL](finite-timed-hypermtl-model-checking.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

No proof prerequisite is linked yet. The reduction uses undecidability of halting for deterministic channel machines; see the missing prerequisites below.

## Expansion

- Define a deterministic channel machine $\mathcal S = (S, s_0, s_{\mathrm{halt}}, M, \Delta)$: finite sets $S$ of locations and $M$ of messages, locations $s_0 \ne s_{\mathrm{halt}}$, and transitions $\Delta \subseteq S \times \{m!, m? : m \in M\} \times S$ such that $(s, q, s'), (s, q, s'') \in \Delta$ implies $s' = s''$ and a write $(s, m!, s')$ is the only transition leaving $s$; without loss of generality no transition enters $s_0$ or leaves $s_{\mathrm{halt}}$, and every transition $(s_0, q, s')$ is a write with $s' \ne s_{\mathrm{halt}}$. Its configurations $(s, x) \in S \times M^*$ move by $(s, x) \to (s', xm)$ for $(s, m!, s') \in \Delta$ and $(s, mx) \to (s', x)$ for $(s, m?, s') \in \Delta$ (Ho, Zhou and Jones, 2019, proof of Theorem 13).
- Define a deterministic channel machine to be *halting*, or to halt, when some sequence of moves leads from $(s_0, \varepsilon)$ to $(s_{\mathrm{halt}}, x)$ for some $x \in M^*$ (Ho, Zhou and Jones, 2019, proof of Theorem 13).
- Prove that it is undecidable whether a given deterministic channel machine halts (used without proof in Ho, Zhou and Jones, 2019, proof of Theorem 13, citing Brand and Zafiropulo, *On communicating finite-state machines*, 1983).
- Define, for a deterministic channel machine $\mathcal S$, the deterministic untimed finite automaton $\mathcal A$ over $2^{AP}$, with $AP = \{m^!, m^? : m \in M\} \cup \{p^{\mathrm{begin}}, p^{\mathrm{end}}, p^{\mathrm{read}}, p^1, q^1\}$, on the locations $S \cup \{s_1\}$ with initial location $s_0$ and only accepting location $s_{\mathrm{halt}}$: a transition $s \xrightarrow{\{m^?\}} s'$ for each $(s, m?, s') \in \Delta$ and likewise for writes, with $p^{\mathrm{begin}}$ also holding on transitions leaving $s_0$ and $p^{\mathrm{end}}$ on transitions entering $s_{\mathrm{halt}}$, plus the transitions $s_0 \xrightarrow{\{p^{\mathrm{read}}\}} s_{\mathrm{halt}}$ and $s_0 \xrightarrow{\{p^1\}} s_1 \xrightarrow{\{q^1\}} s_{\mathrm{halt}}$ (Ho, Zhou and Jones, 2019, proof of Theorem 13).
- Define the history operator: $\triangleleft_I \varphi$ holds at a time $t$ of a trace if there is an event time $t' < t$ with $t - t' \in I$ at which $\varphi$ holds, and $\varphi$ fails at every event time strictly between $t'$ and $t$ (Ho, Zhou and Jones, 2019, before Theorem 13).
- Define $\psi_1 = \mathsf F\, p^{\mathrm{end}}_a$, where a proposition with subscript $a$ or $b$ is evaluated on the trace $\pi_a$ or $\pi_b$ (Ho, Zhou and Jones, 2019, proof of Theorem 13).
- Define $\psi_2 = \mathsf F(p^{\mathrm{read}}_b \wedge \psi_R) \Rightarrow \mathsf F(p^{\mathrm{read}}_b \wedge \triangleleft_{\ge 1} p^{\mathrm{begin}}_a)$ with $\psi_R = \bigvee_{m \in M} m^?_a$, where a proposition with subscript $a$ or $b$ is evaluated on the trace $\pi_a$ or $\pi_b$ (Ho, Zhou and Jones, 2019, proof of Theorem 13).
- Define $\psi_3 = \bigwedge_{m \in M} \Big(\mathsf F(q^1_b \wedge m^?_a) \Rightarrow \big(\mathsf F(p^{\mathrm{begin}}_a \wedge \mathsf F\, p^1_b) \wedge \mathsf F(q^1_b \wedge \triangleleft_{=1} p^1_b) \Rightarrow \mathsf F(p^1_b \wedge m^!_a)\big)\Big)$, where a proposition with subscript $a$ or $b$ is evaluated on the trace $\pi_a$ or $\pi_b$ (Ho, Zhou and Jones, 2019, proof of Theorem 13).
- Define $\psi_4 = \bigwedge_{m \in M} \Big(\mathsf F(p^1_b \wedge m^!_a) \Rightarrow \mathsf F(p^{\mathrm{end}}_a \wedge \triangleleft_{<1} p^1_b) \vee \big(\mathsf F(q^1_b \wedge \triangleleft_{=1} p^1_b) \Rightarrow \mathsf F(q^1_b \wedge m^?_a)\big)\Big)$, where a proposition with subscript $a$ or $b$ is evaluated on the trace $\pi_a$ or $\pi_b$ (Ho, Zhou and Jones, 2019, proof of Theorem 13).
- Define the closed formula $\phi = \exists \pi_a\, \forall \pi_b\, (\psi_1 \wedge \psi_2 \wedge \psi_3 \wedge \psi_4)$ (Ho, Zhou and Jones, 2019, proof of Theorem 13).
- Prove that $\mathcal S$ halts if and only if $[\![\mathcal A]\!]$ satisfies $\phi$ in the asynchronous semantics (Ho, Zhou and Jones, 2019, proof of Theorem 13).
- Prove that a timed automaton satisfies a closed $\forall^*\exists^*$-HyperMTL formula exactly when it does not satisfy the closed $\exists^*\forall^*$-HyperMTL formula obtained by replacing each $\forall$ by $\exists$ and each $\exists$ by $\forall$, keeping the order of the trace variables, and negating the quantifier-free part (not covered in Ho, Zhou and Jones, 2019, proof of Theorem 13).
- Prove that the quantifier-free part of $\phi$, after replacing $\triangleleft_{\ge 1} p^{\mathrm{begin}}_a$, $\triangleleft_{=1} p^1_b$ and $\triangleleft_{<1} p^1_b$ by the same operators applied to $p^{\mathrm{begin}}_a \vee p^1_b$, translates into a deterministic [timed automaton](../../../TheoryOfComputation/omega-automata-and-games/timed-automata/timed-automaton.md) with one clock (used without proof in Ho, Zhou and Jones, 2019, proof of Theorem 13, citing Doyen, Geeraerts, Raskin and Reichert, *Realizability of real-time logics*, 2009).

## Sources

- H.-M. Ho, R. Zhou and T. M. Jones, [*On Verifying Timed Hyperproperties*](https://doi.org/10.4230/LIPIcs.TIME.2019.20), TIME 2019, LIPIcs 147, article 20, §2 (finite semantics and model checking, pp. 20:4–8); Theorem 13 and its reduction, pp. 20:10–12 (asynchronous undecidability). For the comparisons, see Lemma 10 and Theorem 11 (p. 20:9), Theorem 12 (p. 20:10), Proposition 17 (p. 20:14) and Proposition 20 (p. 20:16).
- H.-M. Ho, R. Zhou and T. M. Jones, "Timed hyperproperties", *Information and Computation* 280, article 104639, 2021, doi:[10.1016/j.ic.2020.104639](https://doi.org/10.1016/j.ic.2020.104639), the journal version (not compared).
