Extract into C:\Lean\PaperII_Faithful after Module 17 is verified.
cd C:\Lean\PaperII_Faithful
Expand-Archive -Path "$HOME\Downloads\PaperII_Module18_ResidualSemisimpleDescent.zip" -DestinationPath "C:\Lean\PaperII_Faithful" -Force
code .\PaperIIClean\ResidualSemisimpleDescent.lean
lake env lean PaperIIClean/ResidualSemisimpleDescent.lean
$LASTEXITCODE
lake build PaperIIClean.ResidualSemisimpleDescent
$LASTEXITCODE
Require zero errors and warnings, only standard Lean axioms (propext, Classical.choice, Quot.sound) and both exit codes 0.
See alignment report for remaining obligations. New source is not yet compiled.
