# Source coverage and evidence

The historical formal inventory uses ParityLab revision `9d8d8897391ee35f2f9a0c4e3812ccc6426ef877`. The four remote branch tips were compared. The earlier sign-symmetry note was recovered from revision `ddebc7ab7186d465786870cb8944eda8588a03a6`. This inventory describes those snapshots and inspected written sources. Deleted work from older revisions and untracked working directories were outside its scope.

| Source | Disposition |
| --- | --- |
| Historical formal project | 54 subject modules and two aggregate/audit files. Thirty subject modules contribute their mathematical declarations in full and sixteen contribute selected declarations. Eight subject modules were withheld. The public import root and audit were regenerated. |
| Historical result list | 73 of 109 named final propositions are included. The other 36 concern constructive recovery, oracle/search interfaces or dependent results. Mathematical lemmas from mixed modules were retained when they could be stated and type-checked independently. |
| Historical exports | 18 Lean files included 16 mathematical modules byte-identical to their canonical counterparts and two differing wrappers. Repeated exports count once. |
| Earlier sign-symmetry note | Three fresh Lean proofs with their own statement module, covering endpoint signs, closed walks, and incompatible transformation laws. Their new formalization is identified explicitly. |
| Written sources | The written review inventoried 168 tracked files under papers, reports and the theory exploration directory in the research tree. The nine notes in the first release give self-contained expositions of selected arguments. The project archives also contain exploratory measurements, conjectural estimates and manuscripts mixing mathematics with operational workflows. The original complete manuscripts are outside this release. |
| Companion project | Exact external references are provided for related public results. Its declarations and audits are excluded from the ParityLab verification count. |

The original release contained 76 named propositions. The current collection includes the later elliptic-curve results. Every entry is checked against the [manifest](../formal/proofs.json). Their transitive dependencies can use only the three standard axioms listed in the audit instructions. A kernel check establishes the precise formal statement, including its hypotheses. A written argument and a numerical example have distinct evidence levels. The edition makes no claim of mathematical priority.
