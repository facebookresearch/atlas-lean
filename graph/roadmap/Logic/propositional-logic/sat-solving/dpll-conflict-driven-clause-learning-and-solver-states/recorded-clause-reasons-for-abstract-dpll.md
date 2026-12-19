# Recorded clause reasons for abstract DPLL

**Definition (reason-recording refinement of Nieuwenhuis, Oliveras and Tinelli, Section 2.4, Definitions 2.4 and 2.5 and Example 2.6).** A reason-annotated state has a current clause set $F$ and a trail whose entries are either marked decisions $\ell^d$, with no reason, or pairs $(\ell,R)$, where $\ell$ is a propagated literal and $R$ is its recorded clause reason. Replacing each pair $(\ell,R)$ by $\ell$ and keeping the decision marks recovers the ordinary trail. The initial state has the input clause set and an empty annotated trail.

Write $P\models\neg C$ when every literal of the clause $C$ is false under the trail prefix $P$. A literal $\ell$ is undefined in $P$ when neither $\ell$ nor $\neg\ell$ occurs there. The following rules use the ordinary transition conditions and specify the updates to the annotations. Trail expressions in the conditions have their reasons erased.

- **Decide.** On a permitted decision of $\ell$, append $\ell^d$ and leave the clause set unchanged.
- **UnitPropagate.** With ordinary trail $P$ and clause set $F$, choose a witness $C\vee\ell\in F$ with $P\models\neg C$ and $\ell$ undefined in $P$. Keep the annotated prefix, append $(\ell,C\vee\ell)$, and leave $F$ unchanged.
- **Backjump.** With ordinary trail $P k^d N$ and clause set $F\cup\{C\}$, choose a conflicting clause $C$ in that set and a backjump clause $C'\vee\ell$ such that $P k^d N\models\neg C$, $F\cup\{C\}\models C'\vee\ell$, $P\models\neg C'$, and $\ell$ is undefined in $P$. Require that $\ell$ or $\neg\ell$ occur in $F$, in $C$, or on $P k^d N$. Keep the annotated entries of $P$ unchanged, discard the decision $k^d$ and the suffix $N$ with its reasons, and append $(\ell,C'\vee\ell)$. The clause set is unchanged; the backjump clause need not already belong to it.
- **Learn and Forget.** Apply the ordinary clause-set update. Neither rule changes the annotated trail, so forgetting a clause does not erase a UnitPropagate reason recorded from it.
- **Fail.** When the ordinary Fail rule applies, the result is FailState, which has no trail to annotate.

In both UnitPropagate and Backjump, the witness conditions ensure that the reason contains the appended literal and that every other literal of the reason is false under the prefix to which it is appended.

## Depends on

- [Abstract DPLL with learning](abstract-dpll-with-learning.md)

## Sources

- R. Nieuwenhuis, A. Oliveras and C. Tinelli, "Solving SAT and SAT modulo theories: from an abstract Davis–Putnam–Logemann–Loveland procedure to DPLL(T)", *Journal of the ACM* 53(6):937–977, 2006, <https://www.cs.upc.edu/~roberto/papers/JACM2006.pdf>, Section 2.4, Definitions 2.4 and 2.5 (Basic DPLL rules, Learn, and Forget) and Example 2.6 (saving propagation clauses and using a backjump clause to explain the appended literal).
