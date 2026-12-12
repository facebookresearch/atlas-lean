# Programs: the compiled form of weak call-by-value terms

A *command* is $c ::= \mathsf{ret} \mid \mathsf{var}\ n \mid \mathsf{lam} \mid
\mathsf{app}$ with $n \in \mathbb{N}$, and a *program* is a finite list of commands. The
compilation $\gamma$ sends a term of
[the weak call-by-value λ-calculus $\mathsf{L}$](weak-call-by-value-lambda-calculus-and-its-cost-measures.md) to a program:

$$\gamma\,n = [\mathsf{var}\ n], \qquad
\gamma(s\,t) = \gamma s \mathbin{+\!\!+} \gamma t \mathbin{+\!\!+} [\mathsf{app}], \qquad
\gamma(\lambda s) = \mathsf{lam} :: \gamma s \mathbin{+\!\!+} [\mathsf{ret}].$$

Here $::$ is the list cons and $\mathbin{+\!\!+}$ is concatenation, so a program is the term in
postfix order, with $\mathsf{lam}$ and $\mathsf{ret}$ bracketing the body of an abstraction.
A program $P$ *represents* a value, written $P \rhd \lambda t$, by the single rule
$\gamma t \rhd \lambda t$; so only abstractions are represented, and $P \rhd \lambda t$ says
that $P$ is the compiled body of $\lambda t$.

Sizes count de Bruijn indices in unary, as term size does:

$$\lVert \mathsf{var}\ n \rVert = 1 + n, \qquad \lVert c \rVert = 1 \ \text{for every other
command}, \qquad \lVert P \rVert = 1 + \sum_{c \in P} \lVert c \rVert.$$

Two operations on programs read this bracketing. The partial function $\varphi$ splits a
program after the body of an abstraction, matching $\mathsf{lam}$ with $\mathsf{ret}$ like
parentheses: $\varphi P := \varphi_{0,[]}\,P$, where the auxiliary $\varphi_{k,Q}$ carries the
number $k$ of unmatched $\mathsf{lam}$ commands and the prefix $Q$ already read,

$$\varphi_{0,Q}(\mathsf{ret} :: P) = (Q, P), \qquad
\varphi_{1+k,Q}(\mathsf{ret} :: P) = \varphi_{k,\,Q \mathbin{+\!\!+} [\mathsf{ret}]}\,P,$$

$$\varphi_{k,Q}(\mathsf{lam} :: P) = \varphi_{1+k,\,Q \mathbin{+\!\!+} [\mathsf{lam}]}\,P,
\qquad \varphi_{k,Q}(c :: P) = \varphi_{k,\,Q \mathbin{+\!\!+} [c]}\,P \ \text{for } c =
\mathsf{var}\ n \text{ or } c = \mathsf{app},$$

and $\varphi_{k,Q}$ is undefined on the empty program. Program substitution $P^k_Q$ replaces
the index $k$, counted as the list is traversed:

$$(\mathsf{var}\ k :: P)^k_Q = Q :: P^k_Q, \qquad (\mathsf{var}\ n :: P)^k_Q = \mathsf{var}\
n :: P^k_Q \ (n \ne k), \qquad (\mathsf{lam} :: P)^k_Q = \mathsf{lam} :: P^{1+k}_Q,$$

$$(\mathsf{app} :: P)^k_Q = \mathsf{app} :: P^k_Q, \qquad (\mathsf{ret} :: P)^0_Q =
[\mathsf{ret}], \qquad (\mathsf{ret} :: P)^{1+k}_Q = \mathsf{ret} :: P^k_Q, \qquad
[]^k_Q = [].$$

The rules are the source's, including its notation $Q :: P^k_Q$ for putting the substituted
program in place of the command $\mathsf{var}\ k$.

## Depends on

- [The weak call-by-value λ-calculus and its time and space measures](weak-call-by-value-lambda-calculus-and-its-cost-measures.md)

## Proof depends on

Definitions only; no proof prerequisites.

## Sources

- Yannick Forster, Fabian Kunze and Marc Roth, "The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space", Proceedings of the ACM on Programming Languages 4 (POPL), Article 27, 2020: Section 2.2 (encoding terms as programs), with Definition 2.3 (the compilation
  $\gamma$), Definition 2.4 (the relation $P \rhd s$), the definition of program and command
  size before Lemma 2.1, Definition 2.5 ($\varphi$) and Definition 2.6 (substitution on
  programs). In arXiv:1902.07515v1 these are Definitions 5, 6, 8 and 10 and the size
  definition before Lemma 7.
