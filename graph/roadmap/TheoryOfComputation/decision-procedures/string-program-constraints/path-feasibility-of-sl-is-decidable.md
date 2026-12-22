# Path feasibility of SL is decidable

Whether a loop-free string program built from concatenation, replaceAll with regular patterns, string reversal and two-way finite transducers, with assertions given by recognisable relations, has an execution that satisfies all its assertions is decidable.

There is an algorithm that decides, given a finite alphabet $\Sigma$ and a program $S$ of [the string constraint language SL](string-constraint-language-sl.md) over $\Sigma$, whether $S$ is path-feasible in the sense of [backward propagation decides path feasibility](backward-propagation-decides-path-feasibility.md): whether some words for the input variables of $S$, and for each assignment $y := f(\vec x)$ of $S$ a value of $y$ among the values $f$ allows on $\vec x$, make every assertion of $S$ true.

## Depends on

- [The string constraint language SL](string-constraint-language-sl.md)
- [Backward propagation decides path feasibility](backward-propagation-decides-path-feasibility.md)

## Proof depends on

- [Backward propagation decides path feasibility](backward-propagation-decides-path-feasibility.md)
- [Pre-images of regular languages under concatenation are recognisable](pre-images-under-concatenation-are-recognisable.md)
- [Pre-images of regular languages under two-way transducers are regular](pre-images-under-two-way-transducers-are-regular.md)
- [Straight-line replaceAll with regular patterns is in EXPSPACE](straight-line-replaceall-with-regular-patterns-is-in-expspace.md)

## Remarks

The source's claims beyond the statement above. "Theorem 4.5. The path feasibility problem of SL is decidable with a non-elementary lower-bound." "Proposition 4.6. The SL language satisfies the two semantic conditions RegMonDec and RegInvRel." Its proof opens: "It is sufficient to show that the $\mathrm{replaceAll}_e$ functions and the string operations defined by 2FTs satisfy the RegInvRel condition. The fact that $\mathrm{replaceAll}_e$ for a given regular expression $e$ satisfies the RegInvRel condition was shown in [18]." (Section 4.2; [18] is the 2018 replaceAll paper cited below.) The lower bounds are stated on [path feasibility with two-way transducers is hard for every level of exponential space](sl-with-two-way-transducers-is-hard-for-every-exponential-space.md) and [path feasibility with one-way transducers and replaceAll is hard for every level of exponential space](sl-with-one-way-transducers-and-replaceall-is-hard-for-every-exponential-space.md).

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: Section 3 (the conditions RegMonDec and RegInvRel and Theorem 3.5), Section 4.2 (the grammar (4)), Theorem 4.5, Proposition 4.6 with its proof, and the sentence after that proof.
- T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string constraints with the ReplaceAll function", Proceedings of the ACM on Programming Languages 2 (POPL), Article 3, 2018, doi:[10.1145/3158091](https://doi.org/10.1145/3158091); full version arXiv:1711.03363v1, <https://arxiv.org/abs/1711.03363v1>: Sections 6–8 (the elimination of replaceAll terms by regular constraints on their subject and replacement, for single-letter, constant-word and regular-expression patterns).
