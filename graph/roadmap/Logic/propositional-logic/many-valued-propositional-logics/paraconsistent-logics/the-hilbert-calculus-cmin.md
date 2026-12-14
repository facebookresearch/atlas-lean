# The Hilbert calculus Cmin

Let $\mathrm{For}$ be the set of formulas of the page [PForm](../../../proof-theory/soundness-of-the-propositional-sequent-calculus/pform.md): they are built from the propositional variables $p_n$, $n\in\mathbb N$, with the binary connectives $\wedge$, $\vee$, $\to$ and the unary connective $\neg$. The Hilbert calculus $\mathrm{C_{min}}$ has as its axioms all instances, for formulas $A$, $B$ and $C$ of $\mathrm{For}$, of the eleven schemas

- (Min1) $A\to(B\to A)$;
- (Min2) $(A\to B)\to((A\to(B\to C))\to(A\to C))$;
- (Min3) $A\to(B\to(A\wedge B))$;
- (Min4) $(A\wedge B)\to A$;
- (Min5) $(A\wedge B)\to B$;
- (Min6) $A\to(A\vee B)$;
- (Min7) $B\to(A\vee B)$;
- (Min8) $(A\to C)\to((B\to C)\to((A\vee B)\to C))$;
- (Min9) $A\vee(A\to B)$;
- (Min10) $A\vee\neg A$;
- (Min11) $\neg\neg A\to A$,

and modus ponens as its only rule: from $A$ and $A\to B$ infer $B$. For a set $\Gamma$ of formulas and a formula $A$, a *derivation* of $A$ from $\Gamma$ is a finite sequence of formulas that ends with $A$ and in which each formula is a member of $\Gamma$, an axiom, or follows by modus ponens from two earlier formulas of the sequence. $\Gamma\vdash_{\mathrm{C_{min}}}A$ means that such a derivation exists, and $A$ is a *theorem* of $\mathrm{C_{min}}$ when $\emptyset\vdash_{\mathrm{C_{min}}}A$.

## Remarks

Carnielli and Marcos define $\mathrm{C_{min}}$ in §3.1 (pp. 47–48 of the copy read) by these eleven schemas over the formulas in $\wedge$, $\vee$, $\to$ and $\neg$, with modus ponens as the only rule and derivability from premises in the usual sense; its §2 takes a logic to be a set of formulas, built on a denumerable language, with a consequence relation on it (p. 31), and the page reads this as the countably many variables $p_n$. Carnielli, Coniglio and Marcos (2007) obtain the same calculus from their logic PI, axiomatized by (Ax1)–(Ax10) and modus ponens, where (Ax1)–(Ax10) are (Min1)–(Min10), by adding the axiom $\neg\neg\alpha\to\alpha$ (Definitions 28, 36 and 40, pp. 24, 30 and 31).

The source's claims beyond the statement above, in paraphrase: the deduction metatheorem holds for $\mathrm{C_{min}}$, since it holds for any calculus with (Min1) and (Min2) as theorems and modus ponens as its only rule (Theorem 3.1, p. 48); (Min1)–(Min8) axiomatize positive intuitionistic logic, and (Min9) is not derivable from the other ten schemas (Theorem 3.3, pp. 48–49).

## Depends on

- [PForm](../../../proof-theory/soundness-of-the-propositional-sequent-calculus/pform.md)

## Proof depends on

None.

## Sources

- W. A. Carnielli and J. Marcos, "A taxonomy of C-systems", in W. A. Carnielli, M. E. Coniglio and I. M. L. D'Ottaviano (eds.), *Paraconsistency: The Logical Way to the Inconsistent* (Proceedings of the World Congress held in São Paulo), Marcel Dekker, 2002, doi:[10.1201/9780203910139-3](https://doi.org/10.1201/9780203910139-3); authors' copy [source text](https://www.math.tecnico.ulisboa.pt/~jmarcos/Thesis/10.pdf), reproduced as Chapter 1 of J. Marcos's doctoral thesis and paginated 15–108 there, §2, p. 31 (logics as consequence relations on a denumerable language), §3.1, pp. 47–49 (axioms (Min1)–(Min11), modus ponens and $\mathrm{C_{min}}$; Theorems 3.1 and 3.3).
- W. Carnielli, M. E. Coniglio and J. Marcos, "Logics of formal inconsistency", in D. M. Gabbay and F. Guenthner (eds.), *Handbook of Philosophical Logic*, 2nd edition, vol. 14, Springer, 2007, pp. 1–93, doi:[10.1007/978-1-4020-6324-4_1](https://doi.org/10.1007/978-1-4020-6324-4_1); authors' preprint [source text](https://sqigmath.tecnico.ulisboa.pt/pub/MarcosJ/03-CCM-lfi.pdf), paginated 1–93, Definitions 28, 36 and 40, pp. 24, 30 and 31 (the axioms (Ax1)–(Ax11), PI and $\mathrm{C_{min}}$).
