# Saving and resuming a room with a jar

Jars do not occur in the initial state. A nonstarting room may have a green exit flame in addition to its pink exit. Using that green exit requires Rico to be empty-handed: Rico returns through the containing chest carrying a new jar.

Entering this jar resumes the saved room at the position of the green flame, in its state at the time the jar was made, except that this flame is gone. Leaving after entering the jar returns Rico to the room from which the jar was entered, possibly carrying an object, and destroys the jar. Each jar can therefore be entered only once.

## Depends on

- [Entering and leaving a chest in Recursed](chest-calls.md)
- [Movement and object handling in Recursed](player-actions.md)

## Proof depends on

None.

## Sources

- [Demaine, Kopinsky and Lynch, “Recursed Is Not Recursive: A Jarring Result,” ISAAC 2020, LIPIcs 181, article 50](https://doi.org/10.4230/LIPIcs.ISAAC.2020.50), §2.5, pp. 50:5–50:6.
