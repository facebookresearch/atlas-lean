# Which boundary data determine a wave at a moving wall?

Let $c>0$ and $v\ne\pm c$. Consider the real wave equation $u_{tt}=c^2u_{xx}$ for $t>0$, $x>vt$, with displacement $f$ and velocity $g$ prescribed at time zero on $x>0$. Take smooth data vanishing near $x=0$ so that no corner compatibility conditions intervene. Write $u=F(x+ct)+G(x-ct)$ and fix the additive ambiguity by $F(0)=G(0)=0$. On positive arguments the data give

$$F(s)=\tfrac12 f(s)+\tfrac1{2c}\int_0^s g(y)\,dy,\qquad G(s)=\tfrac12 f(s)-\tfrac1{2c}\int_0^s g(y)\,dy.$$

Among no wall condition, $u=0$, a nontrivial oblique condition $\alpha u_x+\beta u_t=0$, and the pair $u=u_x=0$, the choices admitting a unique classical solution for arbitrary such data are:

- $v>c$: no wall condition. Both profile arguments stay positive throughout the domain.
- $-c<v<c$: either $u=0$, or the oblique condition with $\alpha-c\beta\ne0$. Set $\kappa=(v+c)/(v-c)$. The missing values on $s<0$ are $G(s)=-F(\kappa s)$ for the value condition, and $G(s)=-[(\alpha+c\beta)/(\kappa(\alpha-c\beta))]F(\kappa s)$ for the oblique condition. They are used for $vt<x<ct$.
- $v<-c$: the pair $u=u_x=0$. Extend both $F$ and $G$ by zero to negative arguments. Thus both initial profiles contribute for $x>ct$, only $F(x+ct)$ contributes for $-ct<x<ct$, and the field is zero for $vt<x<-ct$.

Overdetermination here means that some initial data have no solution, not that every choice of data is impossible.

## Depends on

- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): derivatives and traces at the wall are classical. The vanishing near the corner lets the computed profiles join smoothly at zero.

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): in the real characteristic coordinates $s=x+ct$, $r=x-ct$, the wave equation is $u_{sr}=0$. The transformed domain is an intersection of half-planes, so its horizontal and vertical slices are intervals: integrating the mixed derivative gives $u=F(s)+G(r)$. At time zero this yields $F+G=f$ and $c(F^\prime-G^\prime)=g$, giving the positive profiles. At the wall put $s=(v+c)t$, $r=(v-c)t$. Then $u=F(s)+G(r)$ and $\alpha u_x+\beta u_t=(\alpha+c\beta)F^\prime(s)+(\alpha-c\beta)G^\prime(r)$. For $v>c$ there are no unknown profile values; each nontrivial wall condition restricts one or both already prescribed profiles, which can be varied independently away from the corner.
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): when $-c<v<c$, $s>0$ and $r<0$. The value condition gives $G(r)=-F(\kappa r)$, while integration of the derivative condition from zero gives the displayed factor $1/\kappa$. If $\alpha-c\beta=0$ the equation instead restricts $F$ and leaves $G$ undetermined. With no condition $G$ is free. Imposing both $u=0$ and $u_x=0$ forces both profile derivatives to vanish on the wall: differentiating the value trace gives $(v+c)F^\prime+(v-c)G^\prime=0$, and $F^\prime+G^\prime=0$ is independent since $c>0$. This overconstrains the known $F$ in the middle regime. For $v<-c$ both arguments there are negative, so the same two equations and the corner values give both zero extensions. A single value or derivative equation leaves at least one free profile: after choosing one smooth function supported away from zero on the negative axis one can solve the single linear trace relation for the other (if only one derivative appears, the other profile is entirely free). Substitution gives existence for each listed choice and the profile determination proves uniqueness.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=95), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). This classification and the corresponding solution formulas are posed as an exercise in the Problems to §2.6, Problem 7(a–b), printed p. 85; see also (2.3.7)–(2.3.14), pp. 46–47.
