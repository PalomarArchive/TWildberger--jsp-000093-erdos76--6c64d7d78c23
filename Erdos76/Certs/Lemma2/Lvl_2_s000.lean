module

public import Erdos76.Lemma2RangeProps
public import Erdos76.Certs.Lemma2.Layers
meta import Erdos76.ZHex

@[expose] public section

namespace Erdos76.Certs.Lemma2

open Erdos76.CertStream Erdos76.Lemma2Checker Erdos76.ZHex

set_option maxRecDepth 200000

kernel_exists_blocks_true lvl_2_s000_ok_c0 :
    (verifyParentChunk18Simd 2 0 1 0 0 layer2 shared2 layer3) :=
  (zhex_blocks "10,20,1,104L2,20,1I2K2,804J12;!;1,1,4I,4")

theorem lvl_2_s000_ok : ParentSeqVerified 2 layer2 shared2 layer3 0 1 0 0 :=
  
  (.leafSimd lvl_2_s000_ok_c0)
end Erdos76.Certs.Lemma2
