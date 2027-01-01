# Developments are the tangent parts of motions without slip, twist or wobble

Let $M,S\subset\mathbb R^n$ be smooth embedded submanifolds without boundary and of the same dimension, and let $x:I\to M$ and $y:I\to S$ be smooth paths on an interval $I$ of positive length. A **development** of $x$ onto $y$ is a family of linear isometries $\Phi(t):T_{x(t)}M\to T_{y(t)}S$, $t\in I$, onto the target spaces, such that for all $s,t\in I$

$$
\Phi(t)\dot x(t)=\dot y(t),\qquad \Phi(t)\,U_x(t,s)=U_y(t,s)\,\Phi(s),
$$

with $U_x$ and $U_y$ the [tangent parallel transports](tangent-and-normal-parallel-transport.md).

1. If a [contact motion](contact-motion.md) $A$ along $x$ and $y$ neither slips nor twists, then $\Phi(t)=A(t)|_{T_{x(t)}M}$ is a development of $x$ onto $y$.
2. Let $\Phi$ be a development of $x$ onto $y$, let $a\in I$, and let $\Theta:T_{x(a)}M^\perp\to T_{y(a)}S^\perp$ be a linear isometry onto the target space. There is exactly one contact motion $A$ along $x$ and $y$ that neither slips, twists nor wobbles and satisfies $A(t)|_{T_{x(t)}M}=\Phi(t)$ for every $t\in I$ and $A(a)|_{T_{x(a)}M^\perp}=\Theta$.

## Depends on

- [Contact motion of one embedded submanifold on another](contact-motion.md)
- [Tangent and normal parallel transport along a path in Euclidean space](tangent-and-normal-parallel-transport.md)

## Proof depends on

- [Two given tracks and an initial alignment determine a contact motion without twist or wobble](contact-motion-along-two-given-tracks.md)

## Expansion

Compare the notion of a development with the cited definition, which may require $\Phi$ to be smooth in $t$; smoothness follows here from the second condition. The listed prerequisites suffice for the proof.

## Sources

- Joel W. Robbin and Dietmar A. Salamon, *Introduction to Differential Geometry*, version of 12 January 2011, §3.3.4, Definition 3.35 and Lemma 3.36, p. 159 (not read; unverified), for the notion of a development and the question.
- Both assertions are derived here.
