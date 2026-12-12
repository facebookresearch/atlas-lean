# Global consequence of the finite-height translation gives consequence over finite standard Łukasiewicz Kripke models of finite height

Let $K\mathrm{Ł}$ be the class of safe $[0,1]_{\mathrm{Ł}}$-Kripke models over the standard MV-algebra $[0,1]_{\mathrm{Ł}}$, and let $\omega_{\mathrm{h}} K\mathrm{Ł}$ be the class of its models $\langle W, R, e \rangle$ with $W$ finite in which every world $w$ has finite height

$$
\mathrm{h}(w) := \sup\{k \in \mathbb{N} : \text{there are } w_0, \ldots, w_k \in W \text{ with } w_0 = w \text{ and } R w_i w_{i+1} \text{ for all } 0 \le i < k\}.
$$

Write $\neg\alpha := \alpha \to \overline{0}$ and $\alpha \leftrightarrow \beta := (\alpha \to \beta) \cdot (\beta \to \alpha)$. Let $\Gamma \cup \{\varphi\}$ be a finite set of many-valued modal formulas, let $p$ and $q$ be distinct propositional variables that do not occur in $\Gamma \cup \{\varphi\}$, and let

$$
\Xi(p) := \{\square\overline{0} \vee (p \leftrightarrow \square p),\ \square\overline{0} \vee (\square p \leftrightarrow \lozenge p)\}, \qquad \xi(p, q) := q \leftrightarrow (p \cdot \square q), \qquad \psi(p, q) := p \vee \neg p \vee q \vee \neg q.
$$

Then, if $\Gamma \cup \Xi(p) \cup \{\xi(p, q)\} \vdash_{K\mathrm{Ł}} \varphi \vee \psi(p, q)$, also $\Gamma \vdash_{\omega_{\mathrm{h}} K\mathrm{Ł}} \varphi$.

The page assumes that the paths in the height run over $0 \le i < k$, that every world of the finite models on the left has finite height, and that $p$ and $q$ are distinct.

## Remarks

The source's version. The source states: "Lemma 4.7. Let $\Gamma \cup \{\varphi\} \subseteq_{\omega} Fm$ and $p, q \notin \mathcal{V}(\Gamma, \varphi)$. Define $\Xi(p) := \{\square\overline{0} \vee (p \leftrightarrow \square p), \square\overline{0} \vee (\square p \leftrightarrow \lozenge p)\}$, $\xi(p, q) := (q \leftrightarrow p) \cdot \square q$, $\psi(p, q) := p \vee \neg p \vee q \vee \neg q$. Then $\Gamma \vdash_{\omega K\mathrm{Ł}} \varphi$ if and only if $\Gamma, \Xi(p), \xi(p, q) \vdash_{K\mathrm{Ł}} \varphi \vee \psi(p, q)$." (pp. 1595–1596). This version does not hold as printed (see the Expansion). Its proof reads: "from $e(u, \xi(p, q)) = 1$ for each $u \in W$ we get that $e(u, q) = e(u, \square q)a$", and, for the converse, sets "$e(u, q) = e(u, \square q)a$ (observe this is well defined since all worlds have finite height, so we can define $q$ inductively from the worlds with height 0)." (p. 1596). It defines height by "$\mathtt{h}(w) := sup\{k \in \mathbb{N} : \exists w_0, \ldots, w_k$ with $w_0 = w$ and $Rw_iw_{i+1}$ for all $0 \leqslant i \leqslant k\}$" (Definition 2.5, p. 1584), and observes: "Observe that if there exists some cycle in the model, all worlds involved in that cycle (and every predecessor of each world in that cycle in the model) have infinite height." (p. 1585). The page reads the bound in Definition 2.5 as $0 \le i < k$, takes $\xi(p, q) := q \leftrightarrow (p \cdot \square q)$, the formula the proof uses, and adds the hypothesis that every world of the finite models on the left has finite height.

## Expansion

The source's version does not hold as printed. Take $\Gamma = \{\lozenge\overline{1}\}$ and $\varphi = \overline{0}$. One reflexive world satisfies $\Gamma$ globally and gives $\varphi$ the value $0$, so $\Gamma \nvdash_{\omega K\mathrm{Ł}} \varphi$. In a model in $K\mathrm{Ł}$ that satisfies $\Gamma$, $\Xi(p)$ and the printed $\xi(p, q)$ globally, every world has a successor, so $p$ takes at every successor of a world the value it takes at that world; $\xi(p, q) = 1$ forces $q = p$ at each world and $q = 1$ at its successors, so $p = 1$ at every world, and $\psi(p, q)$ takes the value $1$. So the right-hand consequence holds.

## Depends on

- [The standard MV-algebra](standard-mv-algebra.md)
- [Many-valued modal formula](../modal-many-valued-logics/modal-formula.md)
- [Safe many-valued Kripke model](../modal-many-valued-logics/safe-kripke-model.md)
- [Global consequence in many-valued Kripke models](../modal-many-valued-logics/global-consequence.md)

## Proof depends on

None.

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §4.1, Lemma 4.7 and its proof (pp. 1595–1597), with height defined in Definition 2.5 (pp. 1584–1585). Its numbering agrees with the [author's preprint (version 2)](https://arxiv.org/abs/2101.08767v2).
