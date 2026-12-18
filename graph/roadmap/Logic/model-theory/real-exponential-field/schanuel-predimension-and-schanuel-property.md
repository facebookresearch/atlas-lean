# Schanuel predimension, the Schanuel property, and essential counterexamples

Let $F$ be an $E$-field (a field of characteristic $0$ with a homomorphism $\exp : (F, +) \to (F^\times, \cdot)$, such as an ordered exponential field $(K, \exp)$, $\mathbb{R}_{\exp}$, or $\mathbb{C}_{\exp}$), or more generally a partial $E$-domain $(R, A(R), \exp_R)$ embedded in its fraction field.

For subsets $X, Y$ of a field of characteristic $0$, write $\operatorname{td}(X / Y)$ for the transcendence degree of the field extension $\mathbb{Q}(X, Y) / \mathbb{Q}(Y)$ (with $\operatorname{td}_{\mathbb{Q}}(X) = \operatorname{td}(X / \emptyset)$), and write $\langle X \rangle_{\mathbb{Q}}$ for the $\mathbb{Q}$-linear span of $X$ and $\operatorname{ldim}_{\mathbb{Q}}(X / Y)$ for the $\mathbb{Q}$-vector space dimension of $\langle X \cup Y \rangle_{\mathbb{Q}} / \langle Y \rangle_{\mathbb{Q}}$ (with $\operatorname{ldim}_{\mathbb{Q}}(X) = \operatorname{ldim}_{\mathbb{Q}}(X / \emptyset)$).

**Schanuel predimension.** For a finite tuple $\bar{a} = (a_1, \dots, a_n)$ from $A(R)$ (with $n \ge 0$) and a subset $B \subseteq A(R)$, the *predimension* of $\bar{a}$ over $B$ is

$$
\delta(\bar{a} / B) = \operatorname{td}\bigl(\bar{a}, \exp(\bar{a}) / B, \exp(B)\bigr) - \operatorname{ldim}_{\mathbb{Q}}(\bar{a} / B).
$$

When $B = \emptyset$, this is $\delta(a_1, \dots, a_n) = \operatorname{td}_{\mathbb{Q}}(a_1, \dots, a_n, \exp(a_1), \dots, \exp(a_n)) - \operatorname{ldim}_{\mathbb{Q}}(a_1, \dots, a_n)$; for the empty tuple ($n = 0$), $\delta() = 0$.

**Schanuel property and Schanuel's conjecture.** An $E$-field (in particular, an ordered exponential field) $(K, \exp)$ has the *Schanuel property* if $\delta(a_1, \dots, a_n) \ge 0$ for every integer $n \ge 0$ and every tuple $(a_1, \dots, a_n) \in K^n$.

- The *real Schanuel conjecture* ($\mathrm{SC}_{\mathbb{R}}$) is the statement that for every integer $n \ge 1$ and every $\mathbb{Q}$-linearly independent tuple $(\alpha_1, \dots, \alpha_n) \in \mathbb{R}^n$,

    $$
    \operatorname{td}_{\mathbb{Q}}\bigl(\mathbb{Q}(\alpha_1, \dots, \alpha_n, e^{\alpha_1}, \dots, e^{\alpha_n})\bigr) \ge n.
    $$

- The *complex Schanuel conjecture* is the analogous statement for all $n \ge 1$ and $\mathbb{Q}$-linearly independent tuples $(\alpha_1, \dots, \alpha_n) \in \mathbb{C}^n$ (that is, $\mathbb{C}_{\exp}$ has the Schanuel property).

**Counterexamples and essential counterexamples.** In an $E$-field or partial $E$-field $F$, a finite tuple $\bar{a} = (a_1, \dots, a_n)$ from $A(F)$ is a *counterexample to the Schanuel property* if $\delta(\bar{a}) < 0$. It is an *essential counterexample* if $\delta(\bar{a}) < 0$ and $\delta(\bar{a}) \le \delta(\bar{c})$ for every finite tuple $\bar{c}$ of elements of $\langle \bar{a} \rangle_{\mathbb{Q}}$.

## Depends on

- [Ordered exponential fields, EXP-fields and the real exponential field](ordered-exponential-fields-and-exp-fields.md)
- [Khovanskii systems and exponential algebraic closure](khovanskii-systems-and-exponential-algebraic-closure.md): provides the definitions of $E$-field and partial $E$-domain

## Proof depends on

None.

## Remarks

Krapp (2019, Doctoral Thesis, §4.6, Definition 4.96, p. 95) states the essential-counterexample inequality for tuples $(c_1, \dots, c_n) \in \operatorname{span}_{\mathbb{Q}}\{a_1, \dots, a_n\}^n$ of the same length $n$ as $\bar{a}$, whereas Kirby (`arXiv:0810.4285v2`, §1, p. 2) quantifies over all finite tuples $\bar{c}$ from $\langle \bar{a} \rangle_{\mathbb{Q}}$; the two formulations agree because $\delta(\bar{c})$ depends only on the $\mathbb{Q}$-linear span $\langle \bar{c} \rangle_{\mathbb{Q}} \subseteq \langle \bar{a} \rangle_{\mathbb{Q}}$, which has dimension at most $n$.

## Sources

- J. Kirby, "Exponential algebraicity in exponential fields", *Bulletin of the London Mathematical Society* 42(5) (2010), 879–890, doi:10.1112/blms/bdq044 (not read; unverified), read in arXiv:0810.4285v2 (10 November 2008, <https://arxiv.org/abs/0810.4285v2>), whose numbering and page numbers are used: §1, pp. 1–2; §5, p. 8.
- L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*, Doctoral Thesis, Universität Konstanz, 2019 (<https://kops.uni-konstanz.de/handle/123456789/47905>): §1, p. 2; §4.6, Definitions 4.91 and 4.96, pp. 92–93, 95.
- L. S. Krapp, "Embedding the prime model of real exponentiation into o-minimal exponential fields", *Bulletin of the London Mathematical Society* 56(3) (2024), 907–913, doi:10.1112/blms.12972 (<https://kops.uni-konstanz.de/handle/123456789/68933>): §1, p. 908.
