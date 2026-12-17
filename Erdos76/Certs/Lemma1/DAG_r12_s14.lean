module

public import Erdos76.Lemma1RangeProps
public import Erdos76.Certs.Lemma1.Layers

@[expose] public section

namespace Erdos76.Certs.Lemma1

open Erdos76.CertStream Erdos76.Lemma1Checker

set_option maxRecDepth 200000

kernel_bool_true dag_r12_s14_c0 : verifyDAGWordChunk 12 9 5 34501 300 layer12 layer13 (raw_nat_list [0x687435210003bc9, 0x786534120003bc9, 0x876542130003beb, 0x875463120003d85, 0x864573210003d85, 0x876543021003bc9, 0x786532041003beb, 0x785364021003d85, 0x763584201003d85, 0x687431052003beb, 0x684375012003d85, 0x673485102003d85, 0x687102543003bc9, 0x786201453003bc9, 0x872160453003d85, 0x861270543003d85, 0x876210354003bc9, 0x782061354003d85, 0x760281534003d85, 0x681072345003d85, 0x670182435003d85, 0x876542130004053, 0x786532041004053, 0x687431052004053, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
kernel_bool_true dag_r12_s14_c1 : verifyDAGWordChunk 12 9 5 34801 300 layer12 layer13 (raw_nat_list [])
kernel_bool_true dag_r12_s14_c2 : verifyDAGWordChunk 12 9 5 35101 170 layer12 layer13 (raw_nat_list [])

theorem dag_r12_s14_ok : DAGRangeVerified 12 9 5 layer12 layer13 34501 770 :=
  (DAGRangeVerified.join (DAGRangeVerified.join (dagRangeVerified_of_chunk dag_r12_s14_c0) (dagRangeVerified_of_chunk dag_r12_s14_c1)) (dagRangeVerified_of_chunk dag_r12_s14_c2))

end Erdos76.Certs.Lemma1
