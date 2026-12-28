# Freeze LTL with order tests on infinite data words

Fix a countably infinite set $\mathcal P$ of atomic propositions and a countably infinite set $\mathcal R$ of registers. The formulas of *freeze LTL* are given by the grammar

$$
\varphi ::= p \mid {\bowtie}\, r \mid \neg\varphi \mid \varphi \vee \varphi \mid \varphi \wedge \varphi \mid \mathsf X \varphi \mid \varphi \,\mathsf U\, \varphi \mid \varphi \,\mathsf R\, \varphi \mid {\downarrow_r} \varphi
$$

with $p \in \mathcal P$, $r \in \mathcal R$ and ${\bowtie} \in \{\lt, =, \gt\}$. The *freeze quantifier* ${\downarrow_r}$ stores the current datum in the register $r$, and the *register test* ${\bowtie}\, r$ compares the current datum with the content of $r$. Formulas are evaluated on an infinite data word $w = (P_0, v_0)(P_1, v_1)\cdots$, where each $P_i$ is a subset of $\mathcal P$ and each datum $v_i$ is a natural number, at a position $i \in \mathbb N$ under a register assignment $\nu : \mathcal R \to \mathbb N$:

- $w, i \models_\nu p$ if $p \in P_i$, and $w, i \models_\nu {\bowtie}\, r$ if $v_i \bowtie \nu(r)$;
- negation, disjunction and conjunction have their usual meaning;
- $w, i \models_\nu \mathsf X \varphi$ if $w, i + 1 \models_\nu \varphi$;
- $w, i \models_\nu \varphi_1 \,\mathsf U\, \varphi_2$ if there is $j \ge i$ with $w, j \models_\nu \varphi_2$ and $w, k \models_\nu \varphi_1$ for every $k$ with $i \le k \lt j$;
- $w, i \models_\nu \varphi_1 \,\mathsf R\, \varphi_2$ if either $w, k \models_\nu \varphi_2$ for every $k \ge i$, or there is $j \ge i$ with $w, j \models_\nu \varphi_1$ and $w, k \models_\nu \varphi_2$ for every $k$ with $i \le k \le j$;
- $w, i \models_\nu {\downarrow_r} \varphi$ if $w, i \models_{\nu'} \varphi$, where $\nu'$ maps $r$ to $v_i$ and agrees with $\nu$ on every other register.

A *sentence* is a formula in which each register test ${\bowtie}\, r$ occurs inside a subformula ${\downarrow_r} \psi$ that freezes the same register. For a sentence $\varphi$ the register assignment does not matter at position $0$, and $w \models \varphi$ means that $w, 0 \models_\nu \varphi$ for an arbitrary $\nu$. Dropping freeze quantifiers and register tests leaves the formulas of [linear temporal logic](../../linear-temporal-logic/formula.md), here with $\vee$ and $\mathsf R$ taken as primitive connectives. The usual abbreviations are used: $\varphi \to \psi$ is $\neg\varphi \vee \psi$, $\mathsf F \varphi$ is $\mathit{true} \,\mathsf U\, \varphi$, where $\mathit{true}$ is $p \vee \neg p$ for some proposition $p$, and $\mathsf G \varphi$ is $\neg \mathsf F \neg \varphi$.

## Depends on

- [Formulas of linear temporal logic](../../linear-temporal-logic/formula.md)

## Proof depends on

None.

## Sources

- B. Bollig, K. Quaas and A. Sangnier, *The complexity of flat freeze LTL*, Logical Methods in Computer Science 15(3), paper 33 (2019), doi:10.23638/LMCS-15(3:33)2019, read in arXiv:1609.06124v8, the journal version: Definition 2.2, its semantics and sentences (§2.2, p. 33:5). <https://arxiv.org/abs/1609.06124v8>
