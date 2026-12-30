# Two given tracks and an initial alignment determine a contact motion without twist or wobble

Let $M,S\subset\mathbb R^n$ be smooth embedded submanifolds without boundary and of the same dimension, and let $x:I\to M$ and $y:I\to S$ be smooth paths on an interval $I$ of positive length. Let $a\in I$ and let $A_0\in O(n)$ satisfy $A_0T_{x(a)}M=T_{y(a)}S$.

There is exactly one [contact motion](contact-motion.md) $A:I\to O(n)$ along $x$ and $y$ with $A(a)=A_0$ that neither twists nor wobbles. With the [tangent and normal parallel transports](tangent-and-normal-parallel-transport.md) $U$ and $U^\perp$ it is given for $t\in I$ by

$$
\begin{aligned}
A(t)u&=U_y(t,a)\,A_0\,U_x(a,t)\,u &&\text{for }u\in T_{x(t)}M,\\
A(t)v&=U_y^\perp(t,a)\,A_0\,U_x^\perp(a,t)\,v &&\text{for }v\in T_{x(t)}M^\perp .
\end{aligned}
$$

This motion may slip.

## Depends on

- [Contact motion of one embedded submanifold on another](contact-motion.md)
- [Tangent and normal parallel transport along a path in Euclidean space](tangent-and-normal-parallel-transport.md)

## Expansion

Compare the statement with the cited remarks. A formal proof needs the smooth dependence of the transport on its end time.

## Sources

- Joel W. Robbin and Dietmar A. Salamon, *Introduction to Differential Geometry*, version of 12 January 2011, §3.3.3, Remarks 3.32–3.33 and (3.19), p. 158 (not read; unverified), for the question and the notation.
- The existence, the uniqueness and the formula are derived here.
