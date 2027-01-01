# Satisfaction under the guarded translation

Let $\mathfrak A=(A,(P_\sigma)_{\sigma\in\Sigma},f_1,f_2)$ be a [$2$-data structure](local-first-order-logic-with-data.md) over $\Sigma$, let $\mathsf{ge}\notin\Sigma$ be a fresh unary predicate, and write $V=\operatorname{Values}(\mathfrak A)$. The pair extension $\mathfrak A_{\mathsf{ge}}=(A',(P'_\sigma)_{\sigma\in\Sigma\cup\{\mathsf{ge}\}},f'_1,f'_2)$ is defined by

$$
A'=A\uplus(V\times V),
$$

$$
f'_i(a)=f_i(a)\quad(a\in A,\ i\in\{1,2\}),\qquad
f'_i((d_1,d_2))=d_i\quad((d_1,d_2)\in V\times V,\ i\in\{1,2\}),
$$

$$
P'_\sigma=P_\sigma\quad(\sigma\in\Sigma),\qquad
P'_{\mathsf{ge}}=V\times V.
$$

For a [$2$-data structure](local-first-order-logic-with-data.md) $\mathfrak B=(B,(Q_\sigma)_{\sigma\in\Sigma\cup\{\mathsf{ge}\}},g_1,g_2)$, define $\mathfrak B_{\setminus\mathsf{ge}}=(B',(Q'_\sigma)_{\sigma\in\Sigma},g'_1,g'_2)$ by

$$
B'=B\setminus Q_{\mathsf{ge}},\qquad
g'_i(b)=g_i(b)\quad(b\in B',\ i\in\{1,2\}),\qquad
Q'_\sigma=Q_\sigma\setminus Q_{\mathsf{ge}}\quad(\sigma\in\Sigma).
$$

For [first-order formulas with data](local-first-order-logic-with-data.md) over $\Sigma$ and the comparison symbols $\{{}_1{\sim}_1,{}_2{\sim}_2\}$, define $T$ by the following clauses, where $\sigma\in\Sigma$, $i\in\{1,2\}$, $x,y$ are variables and $\psi,\psi'$ are formulas:

$$
\begin{aligned}
T(\sigma(x))&=\sigma(x),\\
T(x\mathrel{{}_i{\sim}_i}y)&=x\mathrel{{}_i{\sim}_i}y,\\
T(x=y)&=(x=y),\\
T(\exists x.\psi)&=\exists x.(\neg\mathsf{ge}(x)\wedge T(\psi)),\\
T(\psi\vee\psi')&=T(\psi)\vee T(\psi'),\\
T(\neg\psi)&=\neg T(\psi).
\end{aligned}
$$

Let $\varphi$ be a sentence in [$\mathrm{dFO}[2,\Sigma]$](local-first-order-logic-with-data.md), let $\mathfrak A\in\mathrm{Data}[2,\Sigma]$, and let $\mathfrak B\in\mathrm{Data}[2,\Sigma\cup\{\mathsf{ge}\}]$ with $Q_{\mathsf{ge}}\ne B$. Both equivalences hold:

$$
\mathfrak A\models\varphi
\quad\Longleftrightarrow\quad
\mathfrak A_{\mathsf{ge}}\models T(\varphi),
$$

$$
\mathfrak B_{\setminus\mathsf{ge}}\models\varphi
\quad\Longleftrightarrow\quad
\mathfrak B\models T(\varphi).
$$

## Depends on

- [Local first-order logic with data](local-first-order-logic-with-data.md)

## Proof depends on

None.

## Expansion

- Prove that $(\mathfrak A_{\mathsf{ge}})_{\setminus\mathsf{ge}}=\mathfrak A$ for every $\mathfrak A\in\mathrm{Data}[2,\Sigma]$ (stated without proof in Bollig–Sangnier–Stietel, Section 4.3.1, proof of Lemma 4.12).
- Prove that for every variable assignment $I$ into $B'=B\setminus Q_{\mathsf{ge}}$ and variables $x,y$, $\mathfrak B_{\setminus\mathsf{ge}}\models_I(x=y)$ iff $\mathfrak B\models_I T(x=y)$ (stated without proof in Bollig–Sangnier–Stietel, Section 4.3.1, proof of Lemma 4.12).
- Prove that for every variable assignment $I$ into $B'$, variables $x,y$ and $i\in\{1,2\}$, $\mathfrak B_{\setminus\mathsf{ge}}\models_I x\mathrel{{}_i{\sim}_i}y$ iff $\mathfrak B\models_I T(x\mathrel{{}_i{\sim}_i}y)$ (stated without proof in Bollig–Sangnier–Stietel, Section 4.3.1, proof of Lemma 4.12).
- Prove that for every variable assignment $I$ into $B'$ and formulas $\psi,\psi'$, if $\mathfrak B_{\setminus\mathsf{ge}}\models_I\psi\iff\mathfrak B\models_I T(\psi)$ and $\mathfrak B_{\setminus\mathsf{ge}}\models_I\psi'\iff\mathfrak B\models_I T(\psi')$, then $\mathfrak B_{\setminus\mathsf{ge}}\models_I(\psi\vee\psi')$ iff $\mathfrak B\models_I T(\psi\vee\psi')$ (stated without proof in Bollig–Sangnier–Stietel, Section 4.3.1, proof of Lemma 4.12).
- Prove that for every variable assignment $I$ into $B'$ and formula $\psi$, if $\mathfrak B_{\setminus\mathsf{ge}}\models_I\psi\iff\mathfrak B\models_I T(\psi)$, then $\mathfrak B_{\setminus\mathsf{ge}}\models_I\neg\psi$ iff $\mathfrak B\models_I T(\neg\psi)$ (stated without proof in Bollig–Sangnier–Stietel, Section 4.3.1, proof of Lemma 4.12).

## Sources

- B. Bollig, A. Sangnier and O. Stietel, "On the Satisfiability of Local First-Order Logics with Data", *Logical Methods in Computer Science* 20(3), 2024, paper 1, pp. 1:1–1:42, <https://doi.org/10.46298/lmcs-20(3:1)2024>; published version arXiv:2307.00831v4, <https://arxiv.org/abs/2307.00831v4>: Section 4.3.1, deletion construction, translation clauses and Lemma 4.12 with its proof.
