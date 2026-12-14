# ATL* and CTL* in Lean 4

This repository contains five Lean formalizations. Projects 01 and 04 give Hilbert-style axiomatizations of original ATL* and ATL* with past, respectively. Projects 02 and 03 establish lower bounds for systems with finitely many fixed rule schemas and theorem-level uniform substitution in the original languages of ATL* and CTL*, respectively.

Project 05 gives a second calculus for original ATL* with a terminating proof-or-countermodel search.

For definitions, axiom lists, and proof sketches for projects 01–05, see the accompanying [Research Note (PDF)](./research_note.pdf).

## Interactive proofs

Open the [Project 05 provability checker](docs/opt/index.html), choose the agent count and enter a formula. **Decide provability** solves an LTL synthesis game and extracts a Hilbert proof or a finite voting countermodel. **Show Proof** links each line to its premises. Download the full text or a Lean replay file. On a negative result the page shows the transition table and a falsifying path. The browser displays automaton and game sizes, controller states and proof extraction statistics. Large instances can exhaust browser resources.

The [original theorem generator](docs/index.html) uses the calculus from Project 01.

## Results

### 01. A finite axiomatization of ATL*

For every fixed positive finite number of agents, `ATLstar.mainClaim` proves soundness and completeness of this axiomatic system in the original ATL* language under perfect-information, perfect-recall, pure-strategy semantics on concurrent game structures. It also proves that derivability is equivalent to the existence of a finite proof accepted by a proof checker, and that validity on finite concurrent game structures is equivalent to unrestricted validity.

This Hilbert-style axiom system consists of 27 axiom schemata and seven kinds of inference rules. Its memory and witness-substitution rules are parameterized by finite data, including update tables and automaton transition tables.

- [Syntax, semantics, rule definitions, and the proof checker](01_ATLstar_finite_axiomatization/lean/ATLstarMain.lean)
- [Soundness](01_ATLstar_finite_axiomatization/lean/ATLstarSoundness.lean)
- [Completeness and the main theorem](01_ATLstar_finite_axiomatization/lean/ATLstarCompleteness.lean)

### 02. No finite fixed-template axiomatization of ATL*

For every fixed positive finite number of agents, `ATLstarMultiAgent.no_finite_ATLstar_fixed` rules out a sound and complete calculus with finitely many fixed rule templates and theorem-level uniform substitution under the same ATL* semantics. The companion theorem `ATLstarMultiAgent.nonfinite_ATLstar_fixed_state` constructs an ATL* state formula that is valid but underivable for any finite list of theorem-admissible templates.

A fixed template specifies a finite list of premises and one conclusion in advance. Its instances are obtained by consistently replacing state and path metavariables with formulas of the appropriate types. This restriction on rule formation allows the two ATL* results to hold together. The calculus in project 01 also uses the memory and witness-substitution rules described above.

- [Typed templates, derivability, and the single-agent reduction](02_ATLstar_no_finite_fixed_template_axiomatization/lean/ATLstarReduction.lean)
- [Realization of auxiliary games and the fixed-agent theorems](02_ATLstar_no_finite_fixed_template_axiomatization/lean/ATLstarMultiAgentRealization.lean)
- [Guide to the single-agent reduction](02_ATLstar_no_finite_fixed_template_axiomatization/docs/single-agent-reduction.md)

### 03. No finite fixed-template axiomatization of CTL*

`CTLstarAdmissible.no_finite_sound_complete` rules out a sound and complete calculus based on finitely many fixed rule templates and theorem-level uniform substitution for the original CTL* language, interpreted on serial Kripke structures. The theorem `CTLstarAdmissible.nonfinite_admissible` gives a valid original-language formula that any given finite list of theorem-admissible templates fails to derive.

- [CTL* syntax, path compression, and the separating formula](03_CTLstar_no_finite_fixed_template_axiomatization/lean/CTLstarCompression.lean)
- [The theorem-admissible case and the main theorem](03_CTLstar_no_finite_fixed_template_axiomatization/lean/CTLstarAdmissible.lean)

### 04. A finite fixed-template axiomatization of ATL* with past

For every fixed positive finite number of agents, `ATLstarPast.PastCompleteness.main_theorem` proves soundness under history-preserving concurrent game semantics and weak completeness for both original ATL* and its extension with previous \(Y\) and since \(S\). Original-language validity uses the standard perfect-information, perfect-recall, pure-strategy semantics. Proofs of original-language formulas may use past operators in intermediate lines.

- [Standalone project and build instructions](04_ATLstar_with_past_fixed_template_axiomatization/README.md)
- [Soundness and completeness theorems](04_ATLstar_with_past_fixed_template_axiomatization/lean/ATLstarPast/PastCompleteness.lean)

### 05. ATL* with a start-and-continue witness rule

`ATLstar.Opt.mainTheorem` proves soundness, weak completeness, finite-model equivalence, and a normal form with one witness step followed by one memory step. It also verifies a terminating proof-or-countermodel search. The checker has a polynomial structural work bound. Given a controller size bound, the quantitative results bound the extracted formulas, their linear type spaces and the number of strict deletion rounds.

**Lean formalization of the end-to-end doubly exponential time bound remains unfinished.** The web application implements the manuscript’s game and proof construction. The terminating Lean procedure enumerates certificates and countermodels. A verified time analysis still needs bounded synthesis and explicit proof generation in Lean.

- [Project guide and quantitative scope](05_ATLstar_double_exponential_proof_construction/README.md)
- [Main theorem](05_ATLstar_double_exponential_proof_construction/lean/ATLstarOpt.lean)

## Lean version and dependencies

Each `lean/lean-toolchain` pins `leanprover/lean4:v4.36.0`. Install Elan and make `lean` and `lake` available on `PATH`. Projects 01–04 build independently. Project 05 depends on project 01 through a relative Lake path. The mathematical support for project 02 is included in its `lean/ATLstarNonfiniteSupport/` directory.

## Build and audit

To build and audit all five projects from the repository root in PowerShell, run the following command.

```powershell
.\scripts\check-all.ps1
```

Pass `-Clean` to rebuild each project from a clean state.

To work on a single project, enter its `lean/` directory, run `lake build`, then run `lake env lean` with the corresponding audit filename in the table. For example, for project 01:

```sh
cd 01_ATLstar_finite_axiomatization/lean
lake build
lake env lean ATLstarAudit.lean
```

| Project | Audit module |
| --- | --- |
| 01 | [ATLstarAudit.lean](01_ATLstar_finite_axiomatization/lean/ATLstarAudit.lean) |
| 02 | [ATLstarNonfiniteAudit.lean](02_ATLstar_no_finite_fixed_template_axiomatization/lean/ATLstarNonfiniteAudit.lean) |
| 03 | [CTLstarNonfiniteAudit.lean](03_CTLstar_no_finite_fixed_template_axiomatization/lean/CTLstarNonfiniteAudit.lean) |
| 04 | [ATLstarPastAudit.lean](04_ATLstar_with_past_fixed_template_axiomatization/lean/ATLstarPastAudit.lean) |
| 05 | [ATLstarOptAudit.lean](05_ATLstar_double_exponential_proof_construction/lean/ATLstarOptAudit.lean) |

The audit modules check theorem statements and use `#print axioms` to report their axiom dependencies. The PowerShell scripts write build and audit logs to each project's `logs/` directory.

In VS Code, open the `lean/` directory of the project you want to work on and enable the Lean 4 extension. Each project also includes a `.code-workspace` file.

## Citation

If you use these Lean formalizations in your research, please cite this repository.

> Mingzheng Lu. *ATL\* and CTL\* in Lean 4*. [GitHub repository](https://github.com/ming65313/ATLstar-Lean).

Machine-readable citation metadata is available in [CITATION.cff](./CITATION.cff).

```bibtex
@misc{lu-atlstar-lean,
  author       = {Lu, Mingzheng},
  title        = {{ATL*} and {CTL*} in {Lean 4}},
  howpublished = {GitHub repository},
  url          = {https://github.com/ming65313/ATLstar-Lean}
}
```
