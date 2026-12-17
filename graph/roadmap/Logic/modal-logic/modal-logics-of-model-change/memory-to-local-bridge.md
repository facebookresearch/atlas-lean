# Memory satisfiability reduces to local bridge satisfiability

There is a computable translation from formulas of $\mathcal{ML}(\mathsf r,\mathsf k)$
to formulas of $\mathcal{ML}(\langle br\rangle)$ that preserves and reflects satisfiability.
On the source side, satisfiability uses initially empty memory. The distinct markers $s,b$
are chosen not to occur in the input formula. There is no normal form assumption on the input.

The translation uses two fresh letters, $s$ for spy worlds and $b$ for bridge worlds. The outer
formula enters the simulated model via a bridge world. To remember a world not yet in memory,
the local bridge steps add an edge to a spy world and an edge back. The test for known is
$\Diamond s$; the translation leaves an already remembered world unchanged.

## Depends on

- [Monomodal memory logic](monomodal-memory-logic.md)
- [Relation-changing modal logics](relation-changing-modal-logics.md)
- [Kripke model](../kripke-semantics/kripke-model.md)

## Proof depends on

- [Add rel](add-rel.md)
- [Update valuation](update-valuation.md)

## Expansion

- Define $\mathit{Cond}_{s,b}$ as the conjunction of $s\wedge[br]\neg s$, $\Box[br]\neg s$, $\Box\Box s$, $\Box[br]\Box\neg s$, $\Box\neg b$ and $\langle br\rangle(b\wedge[br]\neg b\wedge\Box[br]\neg b\wedge\Box\Box b\wedge\Box[br]\Box\neg b\wedge\Box\neg s)$ (Fervari, 2014, Definition 5.2.1).
- Prove that if $\mathcal M,w\models\mathit{Cond}_{s,b}$, then $V(s)$ is totally connected: $(u,v)\in R$ for all $u,v\in V(s)$ (stated without proof in Fervari, 2014, Proposition 5.2.2).
- Prove that if $\mathcal M,w\models\mathit{Cond}_{s,b}$, then no edge joins $w$ and a world outside $V(s)$ in either direction (stated without proof in Fervari, 2014, Proposition 5.2.2).
- Prove that if $\mathcal M,w\models\mathit{Cond}_{s,b}$, then $w\notin V(b)$ (stated without proof in Fervari, 2014, Proposition 5.2.2).
- Prove that if $\mathcal M,w\models\mathit{Cond}_{s,b}$, then $V(b)$ is totally connected (stated without proof in Fervari, 2014, Proposition 5.2.2).
- Prove that if $\mathcal M,w\models\mathit{Cond}_{s,b}$, then no edge joins $w$ and a world of $V(b)$ in either direction (stated without proof in Fervari, 2014, Proposition 5.2.2).
- Define the translation $\mathrm{Tr}(\varphi)=\langle br\rangle(b\wedge\langle br\rangle(\neg s\wedge(\varphi)'))$ by $(p)'=p$, $(\mathsf k)'=\Diamond s$, $(\neg\psi)'=\neg(\psi)'$, $(\psi\wedge\chi)'=(\psi)'\wedge(\chi)'$, $(\Diamond\psi)'=\Diamond(\neg s\wedge\neg b\wedge(\psi)')$ and $(\mathsf r\psi)'=(\neg\Diamond s\to\langle br\rangle(s\wedge\Diamond\neg s\wedge\langle br\rangle(\Diamond s\wedge(\psi)')))\wedge(\Diamond s\to(\psi)')$ (Fervari, 2014, Definition 5.2.3).
- Define, for a model $\mathcal M=(W,R,V)$ with $\mathcal M,s\models\mathit{Cond}_{s,b}$, the memory model $\mathcal M'$ on the worlds $v$ with $(s,v)\notin R$, with $R$ and $V$ restricted to them and empty memory (Fervari, 2014, proof of Theorem 5.2.4).
- Define, for a set $M_0$ of worlds of $\mathcal M'$, the relation $R(M_0)=R\cup\{(s,t),(t,s): t\in M_0\}$ (Fervari, 2014, proof of Theorem 5.2.4).
- Prove that if $\mathcal M,s\models\mathrm{Tr}(\varphi)\wedge\mathit{Cond}_{s,b}$, then for every world $v$ of $\mathcal M'$, every set $M_0$ of its worlds and every subformula $\psi$ of $\varphi$, $\psi$ holds at $v$ in $\mathcal M'$ with memory $M_0$ if and only if $(\psi)'$ holds at $v$ in $(W,R(M_0),V)$ (Fervari, 2014, proof of Theorem 5.2.4).
- Define, for a model $(W,R,V)$ and worlds $s,b\notin W$, its extension with the worlds $W\cup\{s,b\}$, the relation $R\cup\{(s,s),(b,b)\}$, and $V$ extended by making $s$ true exactly at $s$ and $b$ true exactly at $b$ (Fervari, 2014, proof of Theorem 5.2.4).
- Prove that this extension satisfies $\mathit{Cond}_{s,b}$ at $s$ (stated without proof in Fervari, 2014, proof of Theorem 5.2.4).
- Prove that $\psi$ holds at a world $w$ of $(W,R,V)$ with memory $M$ if and only if $(\psi)'$ holds at $w$ in the extension with the edge $(s,b)$ and the edges in both directions between $s$ and the worlds of $M$ added (stated without proof in Fervari, 2014, proof of Theorem 5.2.4).

## Sources

- R. A. Fervari, *Relation-Changing Modal Logics*, accepted PhD thesis, Universidad Nacional de Córdoba, 2014 ([thesis PDF](https://meals-project.eu/sites/default/files/thesis_0.pdf)): §5.2, Definitions 5.2.1 and 5.2.3, Proposition 5.2.2 and Theorems 5.2.4–5.2.5, pp. 58–61.
