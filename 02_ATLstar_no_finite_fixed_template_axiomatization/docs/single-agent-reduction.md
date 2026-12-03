# The Single-Agent Reduction from CTL* to ATL*

## The theorem

A rule consists of a finite list of fixed premise templates and one fixed conclusion template. The system allows type-correct instantiation of state and path metavariables and theorem-level uniform substitution of state formulas for propositional letters. Axioms are rules with empty premise lists.

For single-agent ATL*, no finite list of these rules yields derivability equivalent to validity in the standard semantics. This also rules out systems of this form that are sound and complete for all positive finite agent counts.

## Semantic correspondence

With one agent, the meaning of a coalition modality depends on whether the coalition contains that agent.

- For the empty coalition, every legal path from the current state is an outcome. The coalition modality agrees with the universal path quantifier \(A\).
- For the grand coalition, each legal infinite path can be realized by a perfect-recall strategy, and each strategy has an outcome. The coalition modality agrees with the existential path quantifier \(E\).

Conversely, a serial Kripke structure can be represented as a one-agent concurrent game structure. At each state the agent chooses a legal successor, which the outcome function returns. The two structures have the same legal paths.

In Lean, `project_valid` proves `ATLstarNonfinite.ATL.Valid.{0} a ↔ StandardValid (project a)`. The theorem `embed_valid` supplies the corresponding validity equivalence for the embedding in the other direction.

## Transfer of rules and derivations

`Template` represents fixed syntactic templates. The function `inst` performs type-correct instantiation. The lemmas `Template.project_inst` and `project_us` show that projection commutes with template instantiation and theorem-level uniform substitution, respectively.

The theorem `projected_admissible` uses the validity correspondence to transfer theorem-admissibility from ATL* rules to their CTL* translations. The theorem `project_derivable` translates ATL* derivations into derivations in the corresponding CTL* system.

`ATLstarNonfinite.CTLAdmissible.nonfinite_admissible` yields a valid CTL* formula that the translated system cannot derive. Applying `embed` gives a valid ATL* formula. An ATL* derivation of that formula would contradict the CTL* result by `project_derivable` and `project_embed`.

## Lean results

- `nonfinite_ATLstar_one` gives a valid formula omitted by any finite list of theorem-admissible single-agent ATL* templates.
- `no_finite_ATLstar_one` rules out a finite sound and complete single-agent system. Soundness and completeness imply admissibility of the listed rules.
- `no_uniform_finite_ATLstar` uses the single-agent instance to rule out systems of this form covering all positive finite agent counts.

The lower bound for every fixed positive number of agents is proved separately in [ATLstarMultiAgentRealization.lean](../lean/ATLstarMultiAgentRealization.lean). The original-language semantics and the supporting CTL* results are built as part of this project from `lean/ATLstarNonfiniteSupport/`.
