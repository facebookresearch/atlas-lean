# Resolution counterparts of finite logics

A *resolution proof system* on a finite signature $\Sigma$ is a pair $\mathrm{Rs} = (\mathcal{A}, \mathcal{F})$ of a finite $\Sigma$-algebra $\mathcal{A}$ of *verifiers* and an upward-closed family $\mathcal{F} \subseteq \mathcal{P}(|\mathcal{A}|)$ of inconsistent verifier sets. It is a *resolution counterpart* of a logic $\mathcal{L}$ when, under a fixed syntax-directed translation, refutability in $\mathrm{Rs}$ captures finite entailment in $\mathcal{L}$.

Let $V = |\mathcal{A}|$ be the finite carrier of $\mathcal{A}$. Formulas of $\mathrm{Rs}$ are built over propositional variables together with constants naming the verifiers $v \in V$. Derived objects are finite nonempty disjunctions of such formulas, written with an auxiliary disjunction $\vee$ that need not belong to $\Sigma$ and taken up to order and repetition of the disjuncts. The deduction mechanism of $\mathrm{Rs}$ consists of two families of rules, each applied to one disjunct of every premise while the other disjuncts are carried along, and of a rule for the auxiliary disjunction:

- *Resolution rule*: from formulas $\alpha_0(p), \dots, \alpha_{n-1}(p)$ containing a variable $p$, infer $\alpha_0(v_0) \vee \dots \vee \alpha_{n-1}(v_{n-1})$ whenever $V = \{v_0, \dots, v_{n-1}\}$ (with $n = |V|$).
- *Transformation rules*: for each $m$-ary connective $f \in \Sigma$ and verifiers $v_1, \dots, v_m \in V$, replace the subformula $f(v_1, \dots, v_m)$ by its value $f^{\mathcal{A}}(v_1, \dots, v_m) \in V$.
- *Disjunction rule*: once $D \vee E$ is derived from $X$, a refutation of $X \cup \{D\}$ together with one of $X \cup \{E\}$ refutes $X$.

A finite set of formulas $X$ is *refutable* in $\mathrm{Rs}$ if a subset $F \in \mathcal{F}$ of verifier constants is derivable from $X$, or if the disjunction rule refutes it.

Fix the input translation before considering any entailment. Here is the ground translation used on this page. For a [finite matrix family](strongly-finite-logics-and-logical-matrices.md) $(A_i,D_i)$ with nonempty carriers, take the product algebra with carrier $V=\prod_i A_i$ and put $B_i=\{v\in V:v_i\in D_i\}$. Use the following translation $T$ for every finite premise set $X$ and conclusion $\varphi$:

1. Enumerate all assignments $s$ of the variables of $X$ and $\varphi$ to $V$. Form each ground term $\alpha[s]$ by replacing each variable $p$ by the verifier constant $s(p)$ and retaining each connective and its arguments recursively.
2. For each $i$ with $\varnothing\ne D_i\ne A_i$, evaluate the ground conclusion by the product operations. Whenever its value lies outside $B_i$, include the input $B_i\cup\{\alpha[s]:\alpha\in X\}$ in $T(X,\varphi)$, writing elements of $B_i$ as constants.
3. A fully designated matrix adds no input. A matrix with no designated values adds the empty input only when $X$ is empty.

This construction uses the formula trees and fixed tables, not an entailment test. With this translation, $\mathrm{Rs}$ is a *resolution counterpart* of $\mathcal L$ if for every finite $X$ and every $\varphi$,

$$X\vdash_{\mathcal L}\varphi\quad\Longleftrightarrow\quad\text{every input in }T(X,\varphi)\text{ is refutable in }\mathrm{Rs}.$$

## Depends on

- [Strongly finite logics and logical matrices](strongly-finite-logics-and-logical-matrices.md)

## Proof depends on

None.

## Sources

- Z. Stachniak, *Resolution Proof Systems: An Algebraic Theory*, Kluwer Academic Publishers, 1996, [DOI 10.1007/978-94-015-8622-1](https://doi.org/10.1007/978-94-015-8622-1), Chapters 2 and 3.
