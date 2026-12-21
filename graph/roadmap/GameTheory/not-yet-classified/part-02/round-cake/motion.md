# A legal rotation of three radial cuts

Knife $j$, for $j=0,1,2$, has lifted angle $a_j(t)$ in turns, continuous and nondecreasing in
real time. The protocol uses $0\le t\le1$: the angles satisfy $a_0\le a_1\le a_2\le a_0+1$.
At the finish they occupy the three next starting angles in cyclic order, with the wrap taken
one turn higher. Whenever one reaches its finish during play, all three have arrived. Angles
outside the play interval are immaterial; stationary motion is allowed.

## Sources

- Karlin and Peres, *Game Theory, Alive*, [author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016, Exercise 11.2, p. 203, gives the simultaneous arrival rule. The time interval, ordered lifts and explicit treatment of a stationary cut are modeling choices here.
