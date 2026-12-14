# ATL* with a start-and-continue witness rule

This project formalizes the qualitative results of the December 13, 2026 manuscript on a finite ATL* calculus and doubly exponential proof construction. **Lean formalization of the end-to-end doubly exponential time bound remains unfinished.**

## Interactive decision procedure

Open [the provability checker](../docs/opt/index.html) and select **Decide provability**. With two agents, try `(<<a>> X p & <<b>> X q) -> <<a,b>> X (p & q)` and `<<a>> X p -> <<b>> X p`. Use **Show Proof** to inspect premises and substitutions, **Download proof** for the full text and **Download Lean** for a replay file. From this project's `lean/` directory run

```powershell
lake build ATLstarOpt.Lines
lake env lean --run path/to/certificate.lean
```

The browser implements the construction from §§5–8 separately from the Lean computability proof. It runs in a local worker. The JavaScript implementation and the Lean enumeration have different algorithms. The same Lean checker replays the exported positive certificates.

### From formula to game

1. [engine.js](../docs/opt/engine.js) wraps a path input in \(A\), names distinct strategic subformulas, and constructs the round alphabet from the original and fresh letters. It enumerates compatible start/continue markings. The empty coalition's positive direction and the grand coalition's negative direction have no marking guard.
2. [game.js](../docs/opt/game.js) builds a Büchi monitor for \(\neg\Lambda_\varphi\). It accepts a true root target or guesses a failed obligation and its start time. For a guarded obligation it checks the continuation bit on every later letter. A round-robin index checks positive until debts. Compact ordered trees implement [Piterman determinization](https://arxiv.org/abs/0705.2205). The least infinitely recurring priority is even for the challenger.
3. The model player chooses an input first. The challenger observes it and chooses a legal marking. The reachable parity game is solved by Zielonka recursion, retaining the attractor choices of both players. Identical rows may share a vertex. The chosen action is decoded separately for each row. The controller is minimized and replayed in product with the monitor. An SCC test rules out every reachable cycle with losing minimum priority.

### From the winner to the certificate

* A model win produces the voting structure of §5.1. Each move encodes a positive support index and a vote modulo the number of negative labels plus one. The initial state is 0. For large tables the JSON groups joint moves by the marking they induce. Every legal marking can be realized by unanimous support on its disjoint positive coalitions, neutral support elsewhere, and the prescribed sum of votes. [models.js](../docs/opt/models.js) finds a falsifying lasso and reevaluates the temporal formula by fixed points on that lasso, using the strategy's strategic truth reports.
* A challenger win gives a Mealy controller. Its output and next-state tables are compiled by Boolean case splitting, sharing equal halves. The initial code is zero. The proof generator forms \(\Xi\) and \(\mathsf{Comp}^{\lambda}\) before substitution. It first tries discharging local type conflicts by Hilbert propagation. If needed, reduced ordered binary decision diagrams represent sets of types, the current/next transition relation, predecessor images and until reachability.
* The initial search space is the successor closure of the falsifying types. A dead type may be generalized to a cube only when that cube has no successor outside already refuted regions. An until trap may be enlarged only if it still implies the pending obligation and is closed modulo earlier refutations. For each deletion, the generator proves the exclusion of the whole region from T7, the Boolean laws of X and the earlier exclusions. A trap uses T6 for persistence and T8, T4 and T1 for the contradiction. Boolean decisions are discharged using the propositional schemata and MP.
* Finally US restores the strategic subformulas. The witness rule supplies the shared path, the universal clauses are proved with A2 and Grand, and the memory rule removes the fresh bits. For a path input, A2 and MP recover the requested conclusion. Each displayed line is replayed from its backward references. The positive proof is checkable independently of the game solver. The browser's negative certificates are checked in JavaScript.

### Complexity and verification

The manuscript measures a fully expanded primitive input tree, explicit coalitions and a proof with references. The monitor has at most singly exponentially many Büchi states. Compact trees give a doubly exponential state bound and singly exponentially many priorities. The parity solver uses \(v^{O(d+1)}\) time. The optional controller simplifications only accept rechecked tables. The number of memory bits is logarithmic in the controller size. The Boolean tables introduce no new temporal operators, so the number of distinct linear tests stays singly exponential. The symbolic deletion operations act on at most twice that number of Boolean coordinates. This is the manuscript's doubly exponential construction. The bound concerns the abstract algorithm. Browser runtime depends on the instance and available resources. Large instances can exhaust memory or the JavaScript stack. Stopping or an exception yields no verdict.

After building, run `node scripts/check-web.cjs` from this project directory. It tests 18 proof cases, including nested strategic goals and until traps, and 10 countermodel cases. It checks path transitions and sends all 18 proofs through Lean.


## Build

Keep project 01 at its sibling path. Lake uses its syntax, semantics, automata, game theory, and pure LTL results. Lean 4.36.0 and its standard library suffice. From this directory run

```powershell
.\scripts\check.ps1 -Clean
```

Alternatively run `lake build` and `lake env lean ATLstarOptAudit.lean` in `lean/`. The audit prints the statements and axiom dependencies and runs positive and negative checker examples.

## Results

[ATLstarOpt.lean](lean/ATLstarOpt.lean) contains `ATLstar.Opt.mainTheorem`. For each positive number of agents and each path formula, derivability is equivalent to validity over arbitrary concurrent game structures and to validity over finite structures. Every theorem has an explicit checked proof whose special-rule subsequence is exactly \(W_s,M_f\). Proofs of arbitrary shape are also sound.

The executable function `construct` returns either lines with references or a finite graph. The graph supplies all states, labels and transitions of the countermodel through `Problem.model`. The theorem proves existence of a falsifying path at the initial state. To handle arbitrary path formulas, the construction first works with \(A\alpha\).

| Manuscript | Lean modules | What is checked |
| --- | --- | --- |
| §§3–4 | [Calculus](lean/ATLstarOpt/Calculus.lean), [Policies](lean/ATLstarOpt/Policies.lean), [Soundness](lean/ATLstarOpt/Soundness.lean) | 23 axiom schemes, six rule families, counterstrategies and a shared outcome path |
| §5 | [Game](lean/ATLstarOpt/Game.lean), [Voting](lean/ATLstarOpt/Voting.lean), [Objective](lean/ATLstarOpt/Objective.lean), [Model](lean/ATLstarOpt/Model.lean) | Finite memory determinacy, voting, truth by structural induction on paths with their actual joint actions |
| §§6–7 | [Linear](lean/ATLstarOpt/Linear.lean), [Table](lean/ATLstarOpt/Table.lean), [Controller](lean/ATLstarOpt/Controller.lean), [Extraction](lean/ATLstarOpt/Extraction.lean), [Modal](lean/ATLstarOpt/Modal.lean) | Pure LTL completeness, truth tables, fresh logarithmic memory, compatibility, equation (4), discharge |
| §6 | [Types](lean/ATLstarOpt/Types.lean), [Deletion](lean/ATLstarOpt/Deletion.lean), [Reduction](lean/ATLstarOpt/Reduction.lean) | Executable type deletion, recurrent acceptance, controller validation and bounds on deletion rounds |
| §7 | [Completeness](lean/ATLstarOpt/Completeness.lean), [Lines](lean/ATLstarOpt/Lines.lean) | Normal form, proof replay, explicit lines with zero-based backwards references |
| §8 | [Basis](lean/ATLstarOpt/Basis.lean), [Bounds](lean/ATLstarOpt/Bounds.lean), [Size](lean/ATLstarOpt/Size.lean), [DoubleBound](lean/ATLstarOpt/DoubleBound.lean) | Distinct linear tests and expanded syntax-tree sizes |
| §8 | [Expansion](lean/ATLstarOpt/Expansion.lean), [Checking](lean/ATLstarOpt/Checking.lean) | Cubic expansion bound and polynomial structural checker accounting |

Project 01 supplies a semantic proof of the availability of responses via its automaton certificate theorem. The only way to derive a formula in this project's calculus is through the local instruction expander. It rejects C1–C4 and LC and has no instructions for CM or the old witness rule.

## Implementation choices

- The model player reports a bit vector of state tests. The challenger chooses a full ballot profile. Positive endorsements require unanimity. A free agent can correct the XOR of all tickets. This generates compatible marks and suffices for both directions of the strategic truth lemma.
- Each strategic occurrence has both signs. The universal directions are also included in the global law. Marked implications in those directions are redundant. Empty lists are permitted.
- Linear proofs instantiate each pure Hilbert axiom directly with the corresponding state tests. This avoids a separate US line. The controller uses \(1+\lfloor\log_2(|Q|-1)\rfloor\) bits with Lean's convention for zero. XOR with the initial code resets the memory to zero. Unused codes decode to the initial state.
- [Records](lean/ATLstarOpt/Records.lean), [Graph](lean/ATLstarOpt/Graph.lean), [GraphTest](lean/ATLstarOpt/GraphTest.lean) and [Search](lean/ATLstarOpt/Search.lean) implement an exhaustive, terminating fallback. A negative certificate pairs a finite graph with a proof of a pure LTL formula encoding its runs. The search enumerates binary encodings of both kinds of certificates. It is intended as a computability proof. Even tiny inputs may require infeasible search.

## Quantitative boundary

For \(l=\mathrm{nodes}(A\alpha)\), assume the supplied controller has at most \(2^{2^b}\) states. The theorem `double_bound` bounds each of the following four quantities by \(2^{2^{e}}\) with \(e=4l+8l(l+3)+b+67\).

- The syntax-tree node counts of \(\Xi\) and the compatibility formula.
- The numbers \(2^{k(\Xi)}\) and \(2^{k(\mathrm{Comp})}\) of Boolean types on distinct linear tests.

The function `checkWork` charges structural operations on decoded lines. It includes full expansion trees, side-condition scans and sequential reference access. It treats identifier and coalition comparisons as units. `checker_polynomial` bounds that accounting expression. It does not mechanize the Lean runtime or bit-level execution costs.

The theorem `Types.valid_iff` verifies the executable type-deletion algorithm. The theorem `controller_iff` characterizes validity by existence of a finite controller accepted by `validate`. The theorem `test_bounds` applies the bound above to the actual lists of types and the number of strict rounds in the outer and inner deletion loops. This procedure returns a Boolean. The conversion of a successful test to a proof currently takes place in Lean's proposition universe.

An end-to-end time theorem still needs a bounded LTL determinization and parity solver with strategy extraction, a costed implementation of the type-deletion proof generator in §6 with sharing of previous lines, and a costed composition of those algorithms. Project 01 uses a qualitative translation via quantified positions. Finiteness of its monitor alone gives no doubly exponential estimate. The enumeration in `construct` has no such bound.
