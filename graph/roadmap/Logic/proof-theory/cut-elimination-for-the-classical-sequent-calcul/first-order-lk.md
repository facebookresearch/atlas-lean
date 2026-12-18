# The first-order sequent calculus LK

Fix a first-order signature whose function and predicate symbols have specified finite arities. Use disjoint infinite stocks of free-variable and bound-variable symbols. Term expressions are built from variables and applications of function symbols to the prescribed number of arguments, with constants treated as nullary functions. Atomic expressions are predicate symbols applied to the prescribed number of term expressions. Build finite formula expressions from atoms using $\neg$, $\land$, $\lor$, $\supset$ (implication), $\forall$, and $\exists$. Quantifiers bind only bound-variable symbols. In a formula, every occurrence of a bound-variable symbol in a term must be in the scope of a quantifier binding that symbol.

An LK sequent $\Gamma\to\Delta$ is a pair of finite lists of formulas, either of which may be empty. A comma denotes list concatenation. An LK derivation is a finite rooted tree of sequents. Each leaf is an initial sequent $A\to A$ for an atomic formula $A$. Each internal node is equipped with an instance of one of the rules below, with the children as its premises and the node itself as its conclusion. The root is the sequent derived. In the rules, Greek capitals denote arbitrary formula lists, and $A$ and $B$ denote arbitrary formulas.

The structural rules are exchange, contraction, and weakening on each side, followed by cut:

$$
\begin{gathered}
\frac{\Gamma,A,B,\Pi\to\Delta}{\Gamma,B,A,\Pi\to\Delta}\qquad\frac{\Gamma\to\Delta,A,B,\Lambda}{\Gamma\to\Delta,B,A,\Lambda}\\
\frac{A,A,\Gamma\to\Delta}{A,\Gamma\to\Delta}\qquad\frac{\Gamma\to\Delta,A,A}{\Gamma\to\Delta,A}\\
\frac{\Gamma\to\Delta}{A,\Gamma\to\Delta}\qquad\frac{\Gamma\to\Delta}{\Gamma\to\Delta,A}\\
\frac{\Gamma\to\Delta,A\qquad A,\Gamma\to\Delta}{\Gamma\to\Delta}.
\end{gathered}
$$

In the last rule, $A$ is the cut formula. A derivation is cut-free if it uses no instance of that rule.

The propositional rules are:

$$
\begin{gathered}
\frac{\Gamma\to\Delta,A}{\neg A,\Gamma\to\Delta}\qquad\frac{A,\Gamma\to\Delta}{\Gamma\to\Delta,\neg A}\\
\frac{A,B,\Gamma\to\Delta}{A\land B,\Gamma\to\Delta}\qquad\frac{\Gamma\to\Delta,A\qquad\Gamma\to\Delta,B}{\Gamma\to\Delta,A\land B}\\
\frac{A,\Gamma\to\Delta\qquad B,\Gamma\to\Delta}{A\lor B,\Gamma\to\Delta}\qquad\frac{\Gamma\to\Delta,A,B}{\Gamma\to\Delta,A\lor B}\\
\frac{\Gamma\to\Delta,A\qquad B,\Gamma\to\Delta}{A\supset B,\Gamma\to\Delta}\qquad\frac{A,\Gamma\to\Delta,B}{\Gamma\to\Delta,A\supset B}.
\end{gathered}
$$

For the quantifier rules, $M$ is the body of the displayed quantified formula, and $M[x:=u]$ replaces each occurrence of $x$ not bound within $M$ by $u$. The term $t$ may be any term expression whose variable occurrences, if any, are free-variable symbols. The eigenvariable $b$ in universal-right and existential-left is a free-variable symbol that must not occur anywhere in the conclusion of its inference.

$$
\begin{gathered}
\frac{M[x:=t],\Gamma\to\Delta}{\forall x\,M,\Gamma\to\Delta}\qquad\frac{\Gamma\to\Delta,M[x:=b]}{\Gamma\to\Delta,\forall x\,M}\\
\frac{M[x:=b],\Gamma\to\Delta}{\exists x\,M,\Gamma\to\Delta}\qquad\frac{\Gamma\to\Delta,M[x:=t]}{\Gamma\to\Delta,\exists x\,M}.
\end{gathered}
$$

Pure LK has no further rules or initial sequents; in particular, it does not include initial sequents specific to equality.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. R. Buss, “An Introduction to Proof Theory,” in Handbook of Proof Theory, ed. S. R. Buss, Elsevier (1998), Chapter I, §§1.2.1–1.2.3 and 2.3.2–2.3.3, with the variable convention on pp. 31–32. https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookI/ChapterI.pdf
